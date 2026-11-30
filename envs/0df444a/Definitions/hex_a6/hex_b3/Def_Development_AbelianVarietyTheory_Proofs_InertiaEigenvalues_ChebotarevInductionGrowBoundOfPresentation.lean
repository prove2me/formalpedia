-- Prove2me | Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:29:45.111718+00:00
-- url     : https://prove2.me/theorems/a6b3de7c-08f3-4a7c-8345-885a5c9e4334
-- title:
--   Chebotarev Induction Grow Bound Of Presentation
-- statement:
--   Definitions and structural lemmas for Chebotarev Induction Grow Bound Of Presentation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChebotarevInductionGrowBoundOfPresentation.lean

import Mathlib
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentsOfComputes
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfPowMul
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfToLamMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
namespace GlobalTheory.Growth
section Val
variable {R : Type} [CommRing R] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
  {rho : Representation R Γ M}
def val (y : H1 rho) (g : Γ) : M := (Quotient.out y).1 g
end Val
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw}
section Two
variable {r : ℕ} {ρ : GE N →* GL (Fin r) (X.O0 i)} {R : Type} [CommRing R] [Algebra (X.O0 i) R] {κ : GE N →* Rˣ}
  {Q Q' : Finset (PlE D.host)} {V : Fin 2 → PlE D.host}
end Two
section Alg
variable (X i) (M : ℕ) {ι ι' : Type}
def restr (j : ι → ι') : abelian₂ X i M ι' →ₐ[X.O0 i] abelian₂ X i M ι :=
  MonoidAlgebra.mapDomainAlgHom (X.O0 i) (X.O0 i)
    (MonoidHom.mk' (fun g : Del X i M ι' => (Multiplicative.ofAdd (Multiplicative.toAdd g ∘ j) : Del X i M ι)) fun _ _ => rfl)
def genPoly [Fintype ι] (g : Del X i M ι) : MvPolynomial ι (X.O0 i) :=
  ∏ q, (MvPolynomial.X q + 1) ^ (Multiplicative.toAdd g q).val - 1
end Alg
def lowIdeal {O : Type} [CommRing O] {ι : Type} (I : Ideal O) (K : Set ι) (c : ℕ) : Ideal (MvPolynomial ι O) where
  carrier := {F | ∀ m : ι →₀ ℕ, m.degree < c → (∀ j ∈ K, m j = 0) → F.coeff m ∈ I}
  zero_mem' := fun _ _ _ => I.zero_mem
  add_mem' := fun hF hG m h1 h2 => by
    rw [MvPolynomial.coeff_add]
    exact I.add_mem (hF m h1 h2) (hG m h1 h2)
  smul_mem' G F hF m h1 h2 := by
    classical
    rw [smul_eq_mul, MvPolynomial.coeff_mul]
    refine I.sum_mem fun p hp => I.mul_mem_left _ (hF _ ?_ fun j hj => ?_)
    · rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, map_add] at h1
      omega
    · have := h2 j hj
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, Finsupp.add_apply] at this
      omega
variable (X i) in

abbrev Red (M : ℕ) (ι : Type) : Type := abelian₂ X i M ι ⧸ (idl i).map (algebraMap (X.O0 i) (abelian₂ X i M ι))
variable (X i) in

abbrev toRed (M : ℕ) (ι : Type) : abelian₂ X i M ι →ₐ[X.O0 i] Red X i M ι := Ideal.Quotient.mkₐ _ _
section Main
variable {s : X.Sig i} {M R n : ℕ} {d : PlE D.host → (GE N →* Multiplicative (ZMod (X.l i ^ M)))}
  {A : Finset (PlE D.host)} {L : Subgroup (GE N)} {z : GE N} {P : Fin R ⊕ Fin n → PlE D.host}
  {P' : Fin R ⊕ Fin (n + 1) → PlE D.host}
end Main
end GlobalTheory.Growth


