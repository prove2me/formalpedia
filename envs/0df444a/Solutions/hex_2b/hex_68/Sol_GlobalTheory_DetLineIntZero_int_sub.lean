-- Prove2me | solution 1 for GlobalTheory.DetLineIntZero.int_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:48:54.454379+00:00
-- url     : https://prove2.me/submissions/5a1cf282-7927-44a6-bd68-27d01e032dd4

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBoundStatement
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiPolynomialBoundInDirectionStatement
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimate
import Definitions.hex_82.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimate
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoMixedIntegralBoundary
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_49.hex_a4.Thm_GlobalTheory_Mean4O_Cauchy_smooth_sub
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
noncomputable section
open GlobalTheory GlobalTheory.DetLineIntZero
namespace GlobalTheory.DetLineIntZero
theorem _root_.solution {e : ℕ} {M : Man e} (K : Calc M) (v : Fin e → K.V) (f g : M.Fun) (hf : M.Smooth f)
    (hg : M.Smooth g) :
    M.int (fun i => K.c1 (v i)) f - M.int (fun i => K.c1 (v i)) g = M.int (fun i => K.c1 (v i)) (f - g) := by
  have hs : M.Smooth (f - g) := fun σ => Cauchy.smooth_sub (hf σ) (hg σ)
  rw [← K.num_ar f hf v, ← K.num_ar g hg v, ← K.num_ar (f - g) hs v]
  have e : K.ar f = K.ar (f - g) + K.ar g := by rw [map_sub]; abel
  rw [e, MultilinearMap.cons_add]
  ring
end GlobalTheory.DetLineIntZero
