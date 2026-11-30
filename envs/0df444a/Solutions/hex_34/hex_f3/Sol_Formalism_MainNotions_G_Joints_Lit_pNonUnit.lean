-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.Lit.pNonUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:58:45.971325+00:00
-- url     : https://prove2.me/submissions/efee8107-3a99-47a9-a6f2-36df26808af4

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Definitions.hex_b1.hex_ce.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_FinalP
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Definitions.hex_08.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_JointsLit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Formalism.MainNotions.G
open Formalism.BasicNotions Formalism.MainNotions.G IsDedekindDomain NumberField Formalism.MainNotions.G.LatticeSystems
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.Lit
namespace Formalism.MainNotions.G.Joints.Lit
theorem _root_.solution {D : D7} (c : LatCmp D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) :
    ¬ IsUnit ((D.what₂.places.resChar w : ℕ) : (D.gat u w hg).O) := by
  rintro ⟨t, ht⟩
  have hp0 : ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) ≠ 0 :=
    Nat.cast_ne_zero.mpr (D.what₂.places.resChar_prime w).ne_zero
  have hmem : c.embW u w hg ((D.what₂.places.resChar w : ℕ) : D.what₂.LL)⁻¹ ∈
      Set.range (algebraMap (D.gat u w hg).O (D.gat u w hg).Kf) := by
    refine ⟨((t⁻¹ : (D.gat u w hg).Oˣ) : (D.gat u w hg).O), ?_⟩
    rw [map_inv₀, map_natCast]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_natCast (algebraMap (D.gat u w hg).O (D.gat u w hg).Kf), ← ht, ← map_mul, Units.inv_mul,
      map_one]
  have h0 := (c.embW_int u w hg _).mpr hmem
  have h2 : D.what₂.places.val w (((D.what₂.places.resChar w : ℕ) : D.what₂.LL) *
      ((D.what₂.places.resChar w : ℕ) : D.what₂.LL)⁻¹) = 0 := by
    rw [mul_inv_cancel₀ hp0, AddValuation.map_one]
  rw [AddValuation.map_mul, D.what₂.places.val_resChar w] at h2
  have h3 : ((((D.what₂.places.ramIdx w : ℕ) : ℤ)) : WithTop ℤ) ≤ 0 := by
    calc ((((D.what₂.places.ramIdx w : ℕ) : ℤ)) : WithTop ℤ)
        ≤ ((((D.what₂.places.ramIdx w : ℕ) : ℤ)) : WithTop ℤ) +
          D.what₂.places.val w ((D.what₂.places.resChar w : ℕ) : D.what₂.LL)⁻¹ := le_add_of_nonneg_right h0
      _ = 0 := h2
  have h4 := D.what₂.places.ramIdx_pos w
  have h5 : ((D.what₂.places.ramIdx w : ℕ) : ℤ) ≤ 0 := by exact_mod_cast h3
  omega
end Formalism.MainNotions.G.Joints.Lit
