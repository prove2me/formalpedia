-- Prove2me | solution 1 for GlobalTheory.DGamPrimeToLevel.primesLarge_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:45:10.848572+00:00
-- url     : https://prove2.me/submissions/5350903f-8216-4cf5-9f7b-0adee05d8699

import Mathlib
import Definitions.hex_2f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeAutomorphismLcm
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime
import Definitions.hex_a3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLeSuccOfDvdMinkM
import Definitions.hex_dc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntSmulMem
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
import Definitions.hex_5a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimesLargeOfSizesUsed
import Theorems.hex_4d.hex_5b.Thm_GlobalTheory_DGamCoprime_primes_gt
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DGamPrimeToLevel
open Formalism.BasicNotions Formalism.MainNotions NumberField GlobalTheory.IndefiniteRowSideFullHecke.LatticeAutomorphismLcm
namespace GlobalTheory.DGamPrimeToLevel
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hT : TuSize Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x ∧ ∀ i : Fm.Ix x, PrimesLarge (Fm.D x i) := by
  obtain ⟨x0, hT⟩ := hT
  refine ⟨max x0 (Fm.x1 + 1), fun x hx => ?_⟩
  have hx1 : Fm.x1 < x := by linarith [(le_max_right _ _).trans hx]
  exact ⟨hx1, fun i => GlobalTheory.DGamCoprime.primes_gt (Fm.L x i) (Fm.sizes x hx1 i)
    (hT x ((le_max_left _ _).trans hx) i).1⟩
end GlobalTheory.DGamPrimeToLevel
