-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.consequence_two_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:29:58.015083+00:00
-- url     : https://prove2.me/submissions/4246a80b-b7f1-4e4e-9993-22f297ac9254

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_86.hex_5f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_MemCoboundariesOfIsOneCoboundary
import Definitions.hex_c1.hex_e2.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_GammaStableOfGammaQUnitHolds
import Definitions.hex_c5.hex_1f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_DiffOneSmulOfTower
import Definitions.hex_9a.hex_89.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_AffineLineLocalAcyclicityOfStrictHenselianPoints
import Theorems.hex_b8.hex_af.Thm_Formalism_RepresentationBoundsCohomology_N1_aeval_intertwine_on
import Theorems.hex_e1.hex_25.Thm_Formalism_RepresentationBoundsCohomology_N1_aeval_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : GlobalWachProductConsequence := by
  intro O A _ _ _ D _ _ _ _ N γ Q y p ρ P _ _ loc γl Ll Ly hloc hP5 hγ hLy hp d hd
  let NQ : Submodule O D :=
    { carrier := {d | ∃ k : ℕ, Q ^ k • d ∈ N}
      add_mem' := by
        rintro a b ⟨k, hk⟩ ⟨k', hk'⟩
        refine ⟨k + k', ?_⟩
        rw [smul_add]
        refine N.add_mem ?_ ?_
        · rw [pow_add, mul_comm, mul_smul]; exact N.smul_mem _ hk
        · rw [pow_add, mul_smul]; exact N.smul_mem _ hk'
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨k, hk⟩
        exact ⟨k, by rw [smul_comm]; exact N.smul_of_tower_mem c hk⟩ }
  have h1 : Polynomial.aeval γ p d ∈ NQ := aeval_mem NQ γ (fun d hd => hγ d hd) p d ⟨y, hd⟩
  refine hP5 _ h1 fun x => ?_
  rw [aeval_intertwine_on NQ (loc x) γ (γl x) (fun d hd => hγ d hd) (fun d hd => hloc x d hd) p d
    ⟨y, hd⟩]
  exact hp x _ (hLy d hd x)
end Formalism.RepresentationBoundsCohomology.N1
