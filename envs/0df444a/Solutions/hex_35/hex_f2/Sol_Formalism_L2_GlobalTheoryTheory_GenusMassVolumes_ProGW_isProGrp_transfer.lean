-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW.isProGrp_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:57:11.839196+00:00
-- url     : https://prove2.me/submissions/3b49cdbe-d3c0-4b97-8572-c22f5c2f0e92

import Mathlib
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_10.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_ProGTransfer
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_ec.hex_b4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_SmallOrderPrimeLogSumBound
import Definitions.hex_ea.hex_09.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_GramDetIsUnit
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_03.hex_29.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LevelsProGOfSplitAlgebra
import Theorems.hex_c7.hex_eb.Thm_Formalism_L2_G_Triv_SmallOrderPrimeLogSumBound
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Topology Filter
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
open Formalism.UG.P
open Formalism.UG.P
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
theorem _root_.solution {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (g : ℕ) (θ : G₁ →* G₂) (hθ : Continuous θ) (ψ : G₂ → G₁) (hψ : Continuous ψ)
    (Uw : Subgroup G₁) (P : Subgroup G₂) (h1 : ∀ x ∈ Uw, θ x ∈ P) (h2 : ∀ p ∈ P, ψ p ∈ Uw ∧ θ (ψ p) = p)
    (h3 : ∀ x ∈ Uw, ψ (θ x) = x) (hP : IsProGrp g P) : IsProGrp g Uw := by
  unfold IsProGrp at hP ⊢
  obtain ⟨hPc, hPn⟩ := hP
  let e : Uw ≃* P :=
    { toFun := fun x => ⟨θ x.1, h1 x.1 x.2⟩
      invFun := fun p => ⟨ψ p, (h2 p p.2).1⟩
      left_inv := fun x => Subtype.ext (h3 x.1 x.2)
      right_inv := fun p => Subtype.ext (h2 p p.2).2
      map_mul' := fun x y => Subtype.ext (map_mul θ x.1 y.1) }
  have hec : Continuous (e.symm : P → Uw) := by
    show Continuous (fun p : P => (⟨ψ p, (h2 p p.2).1⟩ : Uw))
    exact (hψ.comp continuous_subtype_val).subtype_mk _
  refine ⟨?_, fun N hN hNn => ?_⟩
  · have hs : (Uw : Set G₁) = ψ '' (P : Set G₂) := by
      ext x
      constructor
      · intro hx
        exact ⟨θ x, h1 x hx, h3 x hx⟩
      · rintro ⟨p, hp, rfl⟩
        exact (h2 p hp).1
    rw [hs]
    exact hPc.image hψ
  · have hNo : IsOpen ((N.comap e.symm.toMonoidHom : Subgroup P) : Set P) := by
      rw [Subgroup.coe_comap, MulEquiv.coe_toMonoidHom]
      exact hec.isOpen_preimage _ hN
    obtain ⟨m, hm⟩ := hPn (N.comap e.symm.toMonoidHom) hNo (hNn.comap _)
    refine ⟨m, ?_⟩
    rw [← hm]
    exact (Subgroup.index_comap_of_surjective N (f := e.symm.toMonoidHom) e.symm.surjective).symm
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ProGW
