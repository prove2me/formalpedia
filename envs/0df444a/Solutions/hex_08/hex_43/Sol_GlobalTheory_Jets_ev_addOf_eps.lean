-- Prove2me | solution 1 for GlobalTheory.Jets.ev_addOf_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T13:52:49.659773+00:00
-- url     : https://prove2.me/submissions/9b91dc5a-ffc9-4427-b833-73db3a896fac

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_94.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ContinuousPderivDisc
import Definitions.hex_82.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasSubstAddSqZero
import Theorems.hex_0e.hex_6b.Thm_GlobalTheory_Jets_subst_add_sqZero
import Theorems.hex_a9.hex_ca.Thm_P2M_GlobalTheory_Jets_map_pderiv__1dd9b2916977
import Theorems.hex_6f.hex_89.Thm_GlobalTheory_Jets_C_eps_mul_self
import Theorems.hex_a7.hex_36.Thm_GlobalTheory_Jets_addOf_eps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.Jets
namespace GlobalTheory.Jets
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (d : ℕ) (G : FGLaw R d) (v : Fin d → R) (f : PS R 1 d),
      ev (n := 1) ![addOf (G.mapF (algebraMap R (DualNumber R))) (pt (DualNumber R) d 0)
          (fun i => C (TrivSqZeroExt.inr (v i) : DualNumber R))]
        (MvPowerSeries.map (algebraMap R (DualNumber R)) f) =
      MvPowerSeries.map (algebraMap R (DualNumber R)) f +
        C (DualNumber.eps : DualNumber R) *
          MvPowerSeries.map (algebraMap R (DualNumber R)) (Dof G.F v f) := by
  intro R _ d G v f
  have h := subst_add_sqZero
    (X : Fin 1 × Fin d → PS (DualNumber R) 1 d)
    (fun p : Fin 1 × Fin d => MvPowerSeries.map (algebraMap R (DualNumber R))
          (∑ i : Fin d, C (v i) *
            ev (n := 1) ![pt R d 0, 0] (pderiv R ((1 : Fin 2), i) (G.F p.2))))
    (C DualNumber.eps) (C_eps_mul_self R _)
    (fun p => by rw [constantCoeff_X]; exact IsNilpotent.zero)
    (MvPowerSeries.map (algebraMap R (DualNumber R)) f)
  rw [subst_self, Fintype.sum_prod_type, Fin.sum_univ_one] at h
  unfold Dof
  rw [map_sum]
  simp only [map_mul (MvPowerSeries.map (algebraMap R (DualNumber R)))
    (∑ i : Fin d, _) (pderiv R _ f), map_pderiv' (algebraMap R (DualNumber R)) _ f]
  refine Eq.trans ?_ h
  unfold ev
  congr 1
  funext p
  obtain ⟨l, j⟩ := p
  obtain rfl : l = 0 := Subsingleton.elim _ _
  exact addOf_eps G v j
end GlobalTheory.Jets
