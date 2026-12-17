-- Prove2me | solution 1 for GlobalTheory.T.second_lattice_regular_at_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:47:32.195535+00:00
-- url     : https://prove2.me/submissions/0cab5bb9-4244-4a6c-8a42-bc6751ce7197

import Mathlib
import Definitions.hex_45.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLatticeRegularAtP
import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_49.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLatticeRegularAtPStatement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_a8.hex_73.Thm_GlobalTheory_ConstLat_regAt_secondLat
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y) (κ : F →+* V.X.functionField) {N : ℕ}
    (J : Matrix (Fin N) (Fin N) ℤ) (p n : ℕ) (P Q : Matrix (Fin N) (Fin N) F), p.Prime → IsUnit J.det →
    SecondLat J p n P Q → ∀ x : V.X, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∀ i j,
      RegAt x (((Q.map κ).transpose * J.map (Int.castRingHom V.X.functionField) * Q.map κ) i j) ∧
      RegAt x ((P.map κ * (J.map (Int.castRingHom V.X.functionField))⁻¹ * (P.map κ).transpose) i j) ∧
      RegAt x ((J.map (Int.castRingHom V.X.functionField))⁻¹ i j) ∧ RegAt x ((n : V.X.functionField) * P.map κ i j) ∧
      RegAt x (J.map (Int.castRingHom V.X.functionField) i j) := by
  first | exact @GlobalTheory.ConstLat.regAt_secondLat | exact GlobalTheory.ConstLat.regAt_secondLat | (intros; apply GlobalTheory.ConstLat.regAt_secondLat <;> assumption)
end _root_.GlobalTheory.T
