-- Prove2me | solution 1 for GlobalTheory.Diag.lieMult_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:47:57.277351+00:00
-- url     : https://prove2.me/submissions/1d746e62-38aa-43f2-89ea-ad9558a00a15

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Theorems.hex_19.hex_a3.Thm_GlobalTheory_Diag_exists_prod_iff
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_Diag_epsScaleR_base_comp
import Theorems.hex_42.hex_9e.Thm_GlobalTheory_Diag_isLieEigen_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR epsScaleR IsTangent IsLieComb IsLieBasis OAct epsPt
  IsLieEigen LieMult)
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open TrivSqZeroExt (inl inr)
open GlobalTheory GlobalTheory.Diag
variable {S : Scheme.{0}} {k : Type} [Field k] (t : Sp k ⟶ S) {O : Type} [CommRing O]
  {X : Type} [AddCommGroup X] [Module O X] (τ : O →+* k)
namespace GlobalTheory.Diag
theorem _root_.solution (n : ℕ) :
    LieMult (diagAct S O X) t τ n ↔ Nonempty (Module.Basis (Fin n) k (eigenHom X τ)) := by
  have hg : ∀ a : k, spMap (algebraMap k (DualNumber k)) ≫ t =
      spMap (epsScaleR a) ≫ spMap (algebraMap k (DualNumber k)) ≫ t := epsScaleR_base_comp t
  have key : LieMult (diagAct S O X) t τ n ↔
      ∃ e : Fin n → eigenHom X τ, ∀ d : eigenHom X τ, ∃! c : Fin n → k, d = ∑ i, c i • e i := by
    unfold LieMult
    constructor
    · rintro ⟨v, hv, h⟩
      choose e he hce using fun i => (isLieEigen_iff t τ (v i)).1 (hv i)
      refine ⟨fun i => ⟨e i, hce i⟩, fun d => ?_⟩
      obtain ⟨c, hc, hu⟩ := h (epsVec _ d.1) ((isLieEigen_iff t τ _).2 ⟨d.1, rfl, d.2⟩)
      have hv' : v = fun i => epsVec _ (e i) := funext fun i => (he i).symm
      subst hv'
      refine ⟨c, ?_, fun c' hc' => hu c' ?_⟩
      · apply Subtype.ext
        have := (exists_prod_iff hg c e _).1 hc
        simpa using epsVec_injective this
      · refine (exists_prod_iff hg c' e _).2 ?_
        rw [hc']
        simp
    · rintro ⟨e, h⟩
      refine ⟨fun i => epsVec _ (e i).1, fun i => (isLieEigen_iff t τ _).2 ⟨_, rfl, (e i).2⟩,
        fun w hw => ?_⟩
      obtain ⟨d, rfl, hd⟩ := (isLieEigen_iff t τ w).1 hw
      obtain ⟨c, hc, hu⟩ := h ⟨d, hd⟩
      refine ⟨c, (exists_prod_iff hg c (fun i => (e i).1) _).2 ?_, fun c' hc' => hu c' ?_⟩
      · have := congrArg Subtype.val hc
        simp at this
        rw [this]
      · apply Subtype.ext
        have := epsVec_injective ((exists_prod_iff hg c' (fun i => (e i).1) _).1 hc')
        simpa using this
  rw [key]
  constructor
  · rintro ⟨e, h⟩
    have hli : LinearIndependent k e := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      obtain ⟨z, -, hz⟩ := h 0
      have h0 : a = z := hz a ha.symm
      have h1 : (0 : Fin n → k) = z := hz 0 (by simp)
      rw [h0, ← h1]
      rfl
    have hsp : ⊤ ≤ Submodule.span k (Set.range e) := by
      rintro d -
      obtain ⟨a, ha, -⟩ := h d
      rw [ha]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨Module.Basis.mk hli hsp⟩
  · rintro ⟨b⟩
    exact ⟨b, fun d => ⟨b.repr d, (b.sum_repr d).symm, fun c hc => by rw [hc, b.repr_sum_self]⟩⟩
end GlobalTheory.Diag
