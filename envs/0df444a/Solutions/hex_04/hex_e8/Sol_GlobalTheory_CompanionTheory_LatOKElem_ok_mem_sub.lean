-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatOKElem.ok_mem_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:22:10.37726+00:00
-- url     : https://prove2.me/submissions/b58d3157-9e49-4c25-bf3f-0f039f92a00f

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_CompanionTheory_LatOKElem_mem_sub_of_root
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_CompanionTheory_LatOKElem_bdr_eval
import Theorems.hex_35.hex_5e.Thm_GlobalTheory_CompanionTheory_LatOKElem_exists_data
import Theorems.hex_c2.hex_fd.Thm_GlobalTheory_CompanionTheory_LatOKElem_fk_xi_pow
import Theorems.hex_02.hex_6e.Thm_GlobalTheory_CompanionTheory_LatOKElem_sub_mem_span
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
namespace GlobalTheory.CompanionTheory.LatOKElem
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
    [FiniteDimensional ℚ_[l] K], ∀ x : OK l K, ∃ c : ℕ, ∀ M k : ℕ, 2 * c ≤ M →
      Lat.pk l k (Lat.kP l K x) ∈ Lat.sub (Lat.fk l k) (xi0 l) l M := by
  intro l _ K _ x
  have hx : ‖((x : K) : PadicAlgCl l)‖ ≤ 1 := mem_normInteger.1 x.2
  obtain ⟨E₀, a, v, w, e, c, h0, ha, he, huv⟩ := exists_data l _ hx
  refine ⟨c, fun M k hM => ?_⟩
  refine mem_sub_of_root (fk l k) (xi0 l) l M c k (Fact.out : l.Prime).ne_zero hM (fk_xi_pow l k)
    _ a v w e _ ?_ (sub_mem_span l k _ a ha) he huv
  have h1 : kP l K (x : K) = algClToBdR l ((x : K) : PadicAlgCl l) := rfl
  have h2 : fk l k = (pk l k).comp (wittToBDeRhamPlus (normInteger ℂ_[l]) l) := rfl
  rw [h1, h2, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, bdr_eval, h0,
    map_zero, map_zero]
end GlobalTheory.CompanionTheory.LatOKElem
