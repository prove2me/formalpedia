-- Prove2me | Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaExponentHnfGL
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaExponentHnfGL
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:10:04.653439+00:00
-- url     : https://prove2.me/theorems/9c2b4de6-7035-5b90-a62b-a51c31846933
-- title:
--   Iwasawa Exponent Hnf GL
-- statement:
--   Definitions and structural lemmas for Iwasawa Exponent Hnf GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaExponentHnfGL.lean

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply


set_option autoImplicit false
open GroundTheory.Automorphic GLnLocal Iwasawa
open scoped ValuativeRel
namespace GlobalTheory.HermCount
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ)
abbrev Pos : Type := {p : Fin n × Fin n // p.1 < p.2}
abbrev Res (t : ℕ) : Type := 𝒪[F] ⧸ Ideal.span {uniformizer F ^ t}
abbrev HData (l : Fin n → ℕ) : Type := ∀ p : Pos n, Res F (l p.1.1)
variable {F n}
noncomputable def hnfMat (l : Fin n → ℕ) (a : HData F n l) : Matrix (Fin n) (Fin n) 𝒪[F] :=
  Matrix.of fun i j => if i = j then uniformizer F ^ l i
    else if h : i < j then Quotient.out (a ⟨(i, j), h⟩) else 0
theorem hnfMat_diag (l : Fin n → ℕ) (a : HData F n l) (i : Fin n) :
    hnfMat l a i i = uniformizer F ^ l i := by
  simp [hnfMat]
theorem hnfMat_of_gt (l : Fin n → ℕ) (a : HData F n l) {i j : Fin n} (h : j < i) :
    hnfMat l a i j = 0 := by
  simp [hnfMat, h.ne', not_lt.2 h.le]
noncomputable def hnfF (l : Fin n → ℕ) (a : HData F n l) : Matrix (Fin n) (Fin n) F :=
  (hnfMat l a).map (fun x => (x : F))
theorem det_hnfF (l : Fin n → ℕ) (a : HData F n l) :
    (hnfF l a).det = ∏ i, (uniformizer F : F) ^ l i := by
  rw [Matrix.det_of_upperTriangular]
  · simp [hnfF, hnfMat_diag]
  · intro i j h
    simp [hnfF, hnfMat_of_gt l a (show j < i from h)]
theorem det_hnfF_ne_zero (l : Fin n → ℕ) (a : HData F n l) : (hnfF l a).det ≠ 0 := by
  rw [det_hnfF]
  exact Finset.prod_ne_zero_iff.2 fun i _ =>
    pow_ne_zero _ fun h => (irreducible_uniformizer F).ne_zero (Subtype.ext h)
noncomputable def hnfGL (l : Fin n → ℕ) (a : HData F n l) : GL (Fin n) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (hnfF l a) (det_hnfF_ne_zero l a)
variable (F n) in

def intCosets (k : ℕ) : Set (GL (Fin n) F ⧸ integralGL F n) :=
  {c | (∀ i j, c.out.val i j ∈ (ValuativeRel.valuation F).integer) ∧
    ValuativeRel.valuation F c.out.val.det = ValuativeRel.valuation F (uniformizer F : F) ^ k}
variable (F n) in

abbrev HDataDeg (k : ℕ) : Type := Σ l : {l : Fin n → ℕ // ∑ i, l i = k}, HData F n l.1
noncomputable def hnfCoset {k : ℕ} (s : HDataDeg F n k) : GL (Fin n) F ⧸ integralGL F n :=
  QuotientGroup.mk (hnfGL s.1.1 s.2)
section Basic
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
end Basic
end GlobalTheory.HermCount


