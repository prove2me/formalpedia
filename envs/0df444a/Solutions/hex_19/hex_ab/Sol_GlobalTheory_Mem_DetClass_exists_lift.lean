-- Prove2me | solution 1 for GlobalTheory.Mem.DetClass.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:02:15.879714+00:00
-- url     : https://prove2.me/submissions/ba9a59f6-db99-48cc-a885-1e833370a2a1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Theorems.hex_44.hex_55.Thm_GlobalTheory_Mem_DetClass_exists_eq_tmul_of_fixed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.L2.DIV (AfE RInt h90 U1 conjId)
open Formalism.UG (sigR)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DetClass
variable {L : Type} [Field L] [NumberField L]
variable {F : Type} [Field F] [NumberField F] [Algebra F L]
namespace GlobalTheory.Mem.DetClass
theorem _root_.solution {σ : L →ₐ[F] L} (htr : ∀ x, ∃ t : F, x + σ x = algebraMap F L t) (hrange : (h90 σ).range = U1 σ)
    (ι : AfE F L ≃+* FiniteAdeleRing (𝓞 L) L) (K : Subgroup (Ideles L))
    (hK : ∀ (a : Ideles L) (t : FiniteAdeleRing (𝓞 F) F), (a : AdeleRing (𝓞 L) L).2 = ι (1 ⊗ₜ[F] t) → a ∈ K) :
    ∃ f : U1 σ →* Ideles L ⧸ K, Function.Surjective f ∧ ∀ (x : (AfE F L)ˣ) (h : h90 σ x ∈ U1 σ) (a : Ideles L),
      (a : AdeleRing (𝓞 L) L).2 = ι (x : AfE F L) → f ⟨_, h⟩ = QuotientGroup.mk a := by
  let j : (AfE F L)ˣ →* Ideles L :=
    Units.map ((MonoidHom.inr (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L)).comp
      ι.toRingHom.toMonoidHom)
  have hj : ∀ x, (j x : AdeleRing (𝓞 L) L).2 = ι (x : AfE F L) := fun _ => rfl
  let g : (AfE F L)ˣ →* Ideles L ⧸ K := (QuotientGroup.mk' K).comp j
  have hg : ∀ (x : (AfE F L)ˣ) (a : Ideles L), (a : AdeleRing (𝓞 L) L).2 = ι (x : AfE F L) →
      g x = QuotientGroup.mk a := by
    intro x a ha
    refine QuotientGroup.eq.2 (hK _ 1 ?_)
    change ι ((x⁻¹ : (AfE F L)ˣ) : AfE F L) * (a : AdeleRing (𝓞 L) L).2 = _
    rw [ha, ← map_mul, Units.inv_mul]
    rfl
  let p : (AfE F L)ˣ →* U1 σ := (h90 σ).codRestrict (U1 σ) fun x => hrange ▸ ⟨x, rfl⟩
  have hp : Function.Surjective p := by
    rintro ⟨u, hu⟩
    rw [← hrange] at hu
    obtain ⟨x, rfl⟩ := hu
    exact ⟨x, rfl⟩
  have hker : p.ker ≤ g.ker := by
    intro x hx
    have hx1 : x / conjId σ x = 1 := congrArg Subtype.val hx
    have hx2 : sigR σ _ (x : AfE F L) = x := (congrArg Units.val (div_eq_one.1 hx1)).symm
    obtain ⟨t, ht⟩ := exists_eq_tmul_of_fixed htr _ hx2
    exact (QuotientGroup.eq_one_iff _).2 (hK _ t (by rw [hj, ht]))
  have hf : ∀ x, p.liftOfSurjective hp ⟨g, hker⟩ (p x) = g x := fun x =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨p.liftOfSurjective hp ⟨g, hker⟩, fun d => ?_, fun x h a ha => (hf x).trans (hg x a ha)⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective d
  exact ⟨p (Units.map ((ι.symm.toRingHom.toMonoidHom).comp
    (MonoidHom.snd (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L))) a),
    (hf _).trans (hg _ a (ι.apply_symm_apply _).symm)⟩
end GlobalTheory.Mem.DetClass
