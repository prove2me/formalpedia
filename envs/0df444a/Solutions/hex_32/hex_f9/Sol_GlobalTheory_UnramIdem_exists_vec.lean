-- Prove2me | solution 1 for GlobalTheory.UnramIdem.exists_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:32:52.675582+00:00
-- url     : https://prove2.me/submissions/a0121f1b-9c6e-4ccc-a88f-5af35c2ce861

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.UnramIdem
variable {l : ℕ} [Fact l.Prime]
variable {K LL : FinExt l} {ι : Type} [Fintype ι] (emb : ι → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1))
omit [Fintype ι]
namespace GlobalTheory.UnramIdem
theorem _root_.solution {c : ↥(K0 K)} {M : ℕ} (hM : 0 < M) (hc : c ^ M = 1) :
    ∃ o : ι → ↥(OL LL), ∀ i, ((o i : ↥(OL LL)) : ↥LL.1) = emb i c :=
  ⟨fun i => ⟨emb i c, IsIntegral.of_pow hM (by rw [← map_pow, hc, map_one]; exact isIntegral_one)⟩,
    fun _ => rfl⟩
end GlobalTheory.UnramIdem
