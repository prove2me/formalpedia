-- Prove2me | solution 1 for GlobalTheory.Pst.StLat.acris_mem_clos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:37:46.637001+00:00
-- url     : https://prove2.me/submissions/46a95b15-7d4b-465a-8da8-cc39a95ebfc5

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_a5.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFiltrationApproxByEnvelopeKernelPower
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_2f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AcrisMemBetaAdicClosureAinfAdjoinBeta
import Theorems.hex_86.hex_69.Thm_DividedPowerFiltrationIff_Bridge_mem_filtration_iff_mem_kerTheta_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_MemLoc_acris_basic
import Theorems.hex_bc.hex_75.Thm_GlobalTheory_MemLoc_ev_algebraMap
import Theorems.hex_d8.hex_8c.Thm_GlobalTheory_RingIface_mem_filtration_iff_mem_kerTheta_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.StLat
namespace GlobalTheory.Pst.StLat
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (j : Per.Acris l →+* Per.BdRp l), IsCrisP j → ∀ (ϖ : Per.Fl l),
  (∀ a : Per.Acris0 l, (a : Per.AinfP l) ∈ Sa ϖ) → (∀ n : ℕ, Per.FilP l n = Ideal.span {betaD ϖ ^ n}) →
  ∀ x : Per.Acris l, j x ∈ Clos (Sg ϖ) (betaD ϖ) := by
  intro l _ j hj ϖ hS hF x n
  obtain ⟨N, hN⟩ := hj.bdd n
  obtain ⟨s, z, rfl⟩ := (acris_basic l).2.2.1 x N
  obtain ⟨a, ha⟩ := hN z
  refine ⟨algebraMap (Per.AinfP l) (Per.BdRp l) ((s : Per.AinfP l) + algebraMap (Per.Ainf l) (Per.AinfP l) a),
    ⟨_, add_mem (hS s) (Subalgebra.algebraMap_mem _ a), rfl⟩, ?_⟩
  rw [← Ideal.mem_span_singleton, ← hF, GlobalTheory.RingIface.mem_filtration_iff_mem_kerTheta_pow, map_sub, map_add, map_add, map_mul, map_pow,
    map_natCast, hj.on0, ev_algebraMap, ev_algebraMap]
  rw [ha, map_add]
  ring
end GlobalTheory.Pst.StLat
