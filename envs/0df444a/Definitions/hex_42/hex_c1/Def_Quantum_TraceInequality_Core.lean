-- Prove2me | Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
-- name    : Quantum_TraceInequality_Core
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:55:26.115193+00:00
-- url     : https://prove2.me/theorems/42c18fdb-90ed-5845-a122-45f2fcbcd880
-- title:
--   Core
-- statement:
--   Definitions and structural lemmas for Core, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
set_option autoImplicit true
namespace HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology CStarAlgebra
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
namespace Internal
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {L' : Type*} [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
noncomputable def diagMapCLM (a : K →L[ℂ] K) (b : L' →L[ℂ] L') :
    (WithLp 2 (K × L')) →L[ℂ] (WithLp 2 (K × L')) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ K L').symm :
      K × L' →L[ℂ] WithLp 2 (K × L')).comp <|
    (a.prodMap b).comp ((WithLp.prodContinuousLinearEquiv 2 ℂ K L') :
      WithLp 2 (K × L') →L[ℂ] K × L')
omit [CompleteSpace K] [CompleteSpace L'] in
/-- Componentwise action of the block-diagonal map: `diagMapCLM a b` sends `x`
to `(a x.fst, b x.snd)`. -/
@[simp] lemma diagMapCLM_apply (a : K →L[ℂ] K) (b : L' →L[ℂ] L')
    (x : WithLp 2 (K × L')) :
    diagMapCLM a b x = WithLp.toLp 2 (a x.fst, b x.snd) := by
  rfl
noncomputable def offDiagCLM (a b : K →L[ℂ] K) :
    (WithLp 2 (K × K)) →L[ℂ] (WithLp 2 (K × K)) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ K K).symm :
      K × K →L[ℂ] WithLp 2 (K × K)).comp <|
    (a.prodMap b).comp
      (((ContinuousLinearEquiv.prodComm ℂ K K : (K × K) ≃L[ℂ] (K × K)) :
        (K × K) →L[ℂ] (K × K)).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℂ K K) :
          WithLp 2 (K × K) →L[ℂ] K × K))
omit [CompleteSpace K] in
/-- Componentwise action of `offDiagCLM`. -/
@[simp] lemma offDiagCLM_apply (a b : K →L[ℂ] K) (x : WithLp 2 (K × K)) :
    offDiagCLM a b x = WithLp.toLp 2 (a x.snd, b x.fst) := by
  apply congrArg (WithLp.toLp 2)
  ext <;> rfl
lemma diagMapCLM_star (a : K →L[ℂ] K) (b : L' →L[ℂ] L') :
    star (diagMapCLM a b) = diagMapCLM (star a) (star b) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change inner ℂ (WithLp.toLp 2 ((star a) x.fst, (star b) x.snd)) y =
      inner ℂ x (WithLp.toLp 2 (a y.fst, b y.snd))
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  have h1 := ContinuousLinearMap.adjoint_inner_left a (y.fst) (x.fst)
  have h2 := ContinuousLinearMap.adjoint_inner_left b (y.snd) (x.snd)
  simpa [ContinuousLinearMap.star_eq_adjoint] using congrArg₂ HAdd.hAdd h1 h2
noncomputable def diagStarAlgHom :
    ((K →L[ℂ] K) × (L' →L[ℂ] L')) →⋆ₐ[ℂ]
      ((WithLp 2 (K × L')) →L[ℂ] (WithLp 2 (K × L'))) where
  toFun ab := diagMapCLM ab.1 ab.2
  map_one' := by
    ext x
    cases x
    rfl
  map_mul' a b := by
    ext x
    apply WithLp.ofLp_injective
    simp [diagMapCLM_apply, WithLp.ofLp_toLp]
  map_zero' := by
    ext x
    cases x
    rfl
  map_add' := by
    intro a b
    ext x
    cases x
    rfl
  commutes' r := by
    ext x
    cases x
    rfl
  map_star' ab := by
    symm
    simpa using diagMapCLM_star ab.1 ab.2
end Internal
end HansenPedersen


