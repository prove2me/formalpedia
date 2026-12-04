-- Prove2me | solution 1 for GlobalTheory.NL.CrystallineBase.push_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:38:54.147481+00:00
-- url     : https://prove2.me/submissions/5bf2ac16-4e65-4e7b-8bc7-7c80eab23cef

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictJumps
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_NL_CrystallineBase_fMap_cont
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CrystallineBase
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1000000
namespace GlobalTheory.NL.CrystallineBase
theorem _root_.solution {P : LocPrime l} (AI : LocAinf l P) {K K' LL : FinExt l} (hle : K.1 ≤ K'.1) (T : Lt K LL)
    (H : Subgroup ↥(GK K)) (H' : Subgroup ↥(GK K')) (hm : ∀ g : ↥H, ((g : ↥(GK K)) : GQ l) ∈ GK K')
    (htop : H' = ⊤) (c' : ↥(latticeCocycles (resLat (resLt (K := K) (K' := K') (LL := LL) hle T) H'))) : ∃ c : ↥(latticeCocycles (resLat T H)),
      (∀ g, (c : ↥H → T.V) g = (c' : ↥H' → (resLt (K := K) (K' := K') (LL := LL) hle T).V) (fMap H H' hm htop g)) ∧
      ∀ (b : TW (RW LL) (resLt (K := K) (K' := K') (LL := LL) hle T)) g, Zf AI T H c (toTW hle T b) g = toTW hle T (Zf AI (resLt (K := K) (K' := K') (LL := LL) hle T) H' c' b (fMap H H' hm htop g)) :=
  ⟨⟨fun g => (c' : ↥H' → (resLt (K := K) (K' := K') (LL := LL) hle T).V) (fMap H H' hm htop g),
    ⟨⟨c'.2.1.1.comp (fMap_cont H H' hm htop), fun g g' => c'.2.1.2 (fMap H H' hm htop g) (fMap H H' hm htop g')⟩,
      fun g _ => c'.2.2 _ trivial⟩⟩, fun _ => rfl, fun _ _ => rfl⟩
end GlobalTheory.NL.CrystallineBase
