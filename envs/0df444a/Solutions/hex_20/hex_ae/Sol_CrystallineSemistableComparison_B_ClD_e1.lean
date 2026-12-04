-- Prove2me | solution 1 for CrystallineSemistableComparison.B.ClD.e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:45:46.061025+00:00
-- url     : https://prove2.me/submissions/a3b427d7-0652-4f10-98e7-90ecbfb5a294

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
import Theorems.hex_59.hex_72.Thm_CrystallineSemistableComparison_B_cl_bij
import Theorems.hex_50.hex_c1.Thm_CrystallineSemistableComparison_B_cl_dvd
import Theorems.hex_75.hex_a4.Thm_CrystallineSemistableComparison_B_cl_mm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
variable {m : ℕ} (G : NE m ⥤ ModuleCat.{w} R)
variable {G} {M : Type w'} [AddCommGroup M] [Module R M]
open CrystallineSemistableComparison.B.ClD
variable (D : ClD G M A)
namespace CrystallineSemistableComparison.B.ClD
theorem _root_.solution (k : Fin m) (S : NE m) (y : G.obj (ins k S)) :
    ∃ (n : ℕ) (x : G.obj S), D.ρ (ins k S) (D.f k ^ n) y = (G.map (leIns k S)).hom x := by
  obtain ⟨n, x0, hx0⟩ := D.surj (ins k S) y
  have hx0' : D.ρ (ins k S) ((∏ j ∈ insert k S.1, D.f j) ^ n) y = D.ε (ins k S) x0 := hx0
  obtain ⟨c, hc⟩ := cl_dvd D.f k S.1
  have bS := cl_bij (D.ρ S) D.f S.1 (D.unit S) n
  have bI := cl_bij (D.ρ (ins k S)) D.f S.1 (fun j hj => D.unit (ins k S) j (Finset.mem_insert_of_mem hj)) n
  obtain ⟨x', hx'⟩ := bS.2 (D.ε S (D.ρ₀ (c ^ n) x0))
  refine ⟨n, x', bI.1 ?_⟩
  rw [← D.hρ, hx', D.hε, D.ερ, ← hx0', cl_mm, cl_mm, ← mul_pow, ← mul_pow, mul_comm _ (D.f k), hc]
end CrystallineSemistableComparison.B.ClD
