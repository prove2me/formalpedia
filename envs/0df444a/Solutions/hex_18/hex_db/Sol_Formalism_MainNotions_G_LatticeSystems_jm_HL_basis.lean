-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jm_HL_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:08.47989+00:00
-- url     : https://prove2.me/submissions/758da05c-5d15-47cf-baa2-3c3ee1957bc9

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_29.hex_62.Thm_Formalism_MainNotions_G_LatticeSystems_la_extO_G
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_G_LatticeSystems_H0_eq_twisted_nabla
import Theorems.hex_03.hex_20.Thm_Formalism_MainNotions_G_LatticeSystems_la_basis
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_la_indep
import Theorems.hex_d4.hex_83.Thm_Formalism_MainNotions_G_LatticeSystems_jm_sub_basis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_97.hex_b0.Thm_Formalism_GradedWeylDivisibility_tensorBasis
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (Lv : Lat G v) (hLv : IsLattice (G.P.W v) Lv) :
    ∃ (I : Type) (_ : Finite I) (b0 : Module.Basis I G.Kf (Vsp G.Kf (G.P.lam0 v))),
      HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv = Submodule.span G.O (Set.range b0) := by
  classical
  obtain ⟨g, hg, rfl⟩ := hLv
  have := (G.P.setting v).frac_O
  have hinj : Function.Injective (algebraMap G.O G.Kf) := IsFractionRing.injective G.O G.Kf
  have hI : H0IndepOfBasis G.O G.Kf := la_indep hinj
  have hanti := kp_lamAt_antitone (G.P.lam0 v) (G.P.dom v)
  have hB := fun s : Fin (G.P.n' v) => la_basis hinj G.P.m (lamAt (G.P.lam0 v) s)
    (la_tw (G.P.ι v) (G.P.σ v) s.val g) (la_tw_det _ _ _ g hg)
  choose B b1 b2 b3 b4 using hB
  have hV : Vsp G.Kf (G.P.lam0 v) = tensorLat G.Kf G.Kf
      (fun s => dualWeyl G.Kf (G.P.m + 1) (G.P.m + 1) (nuOf (lamAt (G.P.lam0 v) s))) := by
    unfold Vsp
    congr 1
    funext s
    rw [if_pos (hanti s)]
  have hH : Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val (colSpan (G.P.W v) g)) =
      tensorLat G.O G.Kf (fun s => nablaLTw G.O G.Kf G.P.m (lamAt (G.P.lam0 v) s)
        (la_tw (G.P.ι v) (G.P.σ v) s.val g)) := by
    unfold Hten
    congr 1
    funext s
    beta_reduce
    rw [la_extO_G, H0_eq_twisted_nabla hI _ _ (hanti s) _ (la_tw_det _ _ _ g hg)]
  have hKK : IsFractionRing G.Kf G.Kf :=
    IsLocalization.of_le_isUnit (fun x hx => IsUnit.mk0 x (nonZeroDivisors.ne_zero hx))
  obtain ⟨-, oS⟩ := tensorBasis G.O G.Kf (Fin (G.P.n' v)) (G.P.m + 1) (G.P.m + 1) _ _ B b1 b2
  obtain ⟨kL, kS⟩ := tensorBasis G.Kf G.Kf (Fin (G.P.n' v)) (G.P.m + 1) (G.P.m + 1) _ _ B b3 b4
  have : ∀ s : Fin (G.P.n' v), Finite ↥(ssIdx (G.P.m + 1) (G.P.m + 1) (nuOf (lamAt (G.P.lam0 v) s))) :=
    fun s => (sSIdxFinite (G.P.m + 1) (G.P.m + 1) (nuOf (lamAt (G.P.lam0 v) s))).to_subtype
  unfold HL toV
  obtain ⟨b0, hb0⟩ := jm_sub_basis (O := G.O) _ kL _ (kS.trans hV.symm) _ (oS.trans hH.symm)
  exact ⟨_, inferInstance, b0, hb0⟩
end Formalism.MainNotions.G.LatticeSystems
