-- Prove2me | solution 1 for GlobalTheory.LatChain.exists_ov_or_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:17:07.47934+00:00
-- url     : https://prove2.me/submissions/04bec055-cd34-444a-989f-1aeba718fb34

import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_1e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorTrivialAwayFromBadPrimes
import Theorems.hex_32.hex_5f.Thm_GlobalTheory_LatChain_exists_prime_natCast_mem
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7b.hex_88.Thm_GlobalTheory_ArcLocus_mem_range_j
import Theorems.hex_1e.hex_08.Thm_GlobalTheory_CoverNorm_Isom_mem_range_j
import Theorems.hex_30.hex_96.Thm_GlobalTheory_Mean4O_Cover_RegOverP_isUnit_natCast_stalk_iff
import Theorems.hex_ee.hex_8f.Thm_GlobalTheory_Reg_exists_prime_natCast_mem
import Theorems.hex_ae.hex_a9.Thm_GlobalTheory_SS_CompatCrit_mem_range_j
import Theorems.hex_c0.hex_b4.Thm_GlobalTheory_SS_FinUnion_mem_range_j
import Theorems.hex_2c.hex_5a.Thm_GlobalTheory_SS_Ord_mem_range_j
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_e7.hex_6b.Thm_GlobalTheory_TrueGeo_SmallSec_mem_range_j
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatChain
namespace GlobalTheory.LatChain
theorem _root_.solution {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y) (x : V.X) :
    (∃ l : ℕ, l.Prime ∧ Ov l x) ∨ x ∈ Set.range V.j := by
  by_cases h : ∃ l : ℕ, l.Prime ∧ Ov l x
  · exact Or.inl h
  · refine Or.inr (Isom.mem_range_j V ?_)
    by_contra hne
    have hn : Ideal.absNorm (V.p x).asIdeal ≠ 0 := fun h0 => hne (Ideal.absNorm_eq_zero_iff.1 h0)
    have := (V.p x).isPrime
    obtain ⟨l, hl, hlP⟩ := exists_prime_natCast_mem (V.p x).asIdeal _ hn (Ideal.absNorm_mem _)
    exact h ⟨l, hl, fun hu => (GlobalTheory.Mean4O.Cover.RegOverP.isUnit_natCast_stalk_iff V x l).1 hu hlP⟩
end GlobalTheory.LatChain
