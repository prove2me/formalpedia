-- Prove2me | solution 1 for GlobalTheory.CobCont.contAt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:48:06.021598+00:00
-- url     : https://prove2.me/submissions/431c36be-333b-4c16-94d4-b1cc02006d89

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_c8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneTmulBcrisGaloisLatticeInjectiveStatement
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisLatticePrimePowSmulTendstoZeroStatement
import Definitions.hex_22.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisCoboundaryEventuallyMemPrimePowLatticeStatement
import Definitions.hex_56.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulMem
import Definitions.hex_99.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryMemCocyclesOddPrime
import Theorems.hex_67.hex_3b.Thm_GlobalTheory_CobCont_nbhd
import Theorems.hex_1f.hex_b9.Thm_GlobalTheory_CobCont_cont1
import Theorems.hex_e5.hex_63.Thm_GlobalTheory_CobCont_c_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CobCont
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
namespace GlobalTheory.CobCont
theorem _root_.solution (hl2 : l ≠ 2) (T : QLat LL) (b : TW (OB l ↥(OL LL)) T) (c : Gl l → T.V)
    (hc : IsCobOf (sQ l) T b c) : ContinuousAt c 1 := by
  rw [ContinuousAt, c_one T b c hc]
  intro U hU
  obtain ⟨m, hm⟩ := nbhd l LL T U hU
  rw [Filter.mem_map]
  filter_upwards [cont1 l hl2 LL T b c hc m] with g hg
  obtain ⟨x, hx, e⟩ := hg
  rw [Set.mem_preimage, e]
  exact hm x hx
end GlobalTheory.CobCont
