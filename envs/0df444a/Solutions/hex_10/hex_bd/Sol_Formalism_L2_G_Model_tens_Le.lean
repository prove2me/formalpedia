-- Prove2me | solution 1 for Formalism.L2.G.Model.tens_Le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:49:45.170907+00:00
-- url     : https://prove2.me/submissions/bdb09253-9ff1-4e20-bc31-edc6c1dbfd49

import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LaTwTranspose
import Definitions.hex_77.hex_79.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_EdgePlane
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_7d.hex_52.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterWtAnti
import Theorems.hex_10.hex_08.Thm_Formalism_L2_G_Model_letterWt_anti
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_03.hex_f8.Thm_Formalism_L2_G_Model_Mx_det
import Theorems.hex_20.hex_0b.Thm_Formalism_L2_G_Model_edgeLat_of
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_G_LatticeSystems_H0_eq_twisted_nabla
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_la_indep
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det H0_eq_twisted_nabla la_indep)
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
  {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.L2.G.Model
theorem _root_.solution [Fact p.Prime] (h : HidaSetting p n' W Qq O Kf ι σ j w) (φ : WF p n' ≃+* W) (m r : ℕ) (vec : S → Bool)
    (d : S → ℕ) (pos : S → Fin n') (hmat : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hh : IsUnit hmat.det)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n')) (hg : IsGLW g) (e : Edge W Qq (m + 1))
    (he : IsEdgeBasis p r e (hmat * ((matQ φ g)⁻¹).transpose)) :
    tensorLat O Kf (fun x => H0 O m (letterWt m (d x) (vec x)) (LeAt p ι σ w (pos x).val e)) =
      tensorLat O Kf (fun x => nablaLTw O Kf m (letterWt m (d x) (vec x)) (Mx ι σ w φ r pos hmat g x)) := by
  have hinj : Function.Injective (algebraMap O Kf) := by
    haveI := h.frac_O
    exact IsFractionRing.injective O Kf
  have hw : algebraMap O Kf w ≠ 0 := by
    intro h0
    have hp : (p : W) ≠ 0 := h.p_unif.ne_zero
    have h1 := h.ι_comp (p : W)
    haveI := h.frac_alt
    have h2 : algebraMap W Qq (p : W) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective W Qq)).mpr hp
    have h3 : ι (algebraMap W Qq (p : W)) ≠ 0 := (map_ne_zero ι).mpr h2
    rw [h1, map_natCast, ← h.w_sq, map_pow, h0, zero_pow two_ne_zero] at h3
    exact h3 rfl
  obtain ⟨_, hLe, _⟩ := edgeLat_of h m r e _ he
  congr 1
  funext x
  rw [hLe (pos x).val]
  exact H0_eq_twisted_nabla (la_indep hinj) m _ (letterWt_anti m (d x) (vec x)) _ (Mx_det hw φ r pos hmat hh g hg x)
end Formalism.L2.G.Model
