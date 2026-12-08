-- Prove2me | solution 1 for GlobalTheory.LocGrp.mem_flagN_of_mem_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:41:22.165217+00:00
-- url     : https://prove2.me/submissions/9e2c91cf-72f6-45ff-bb8a-fe33cc2cf98e

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_LocGrp_isLoc_unique
import Theorems.hex_b8.hex_2e.Thm_GlobalTheory_LocGrp_exists_hom
import Theorems.hex_1c.hex_36.Thm_GlobalTheory_LocGrp_mem_flagN_bes
import Theorems.hex_32.hex_01.Thm_GlobalTheory_InfAdeleCM_exists_hom
import Theorems.hex_84.hex_07.Thm_GlobalTheory_SplitCoord_exists_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {n : Type} [Fintype n] [DecidableEq n] {c ρ : ℕ}
namespace GlobalTheory.LocGrp
theorem _root_.solution (B : BesLev D ρ) (s : k) (FA : Frame k B.A.rank n) (F : Frame k B.V.rank (n ⊕ Fin c))
    (hF : p.IsBesFrame B s FA F) (g : GA D B.V) (q : GL (n ⊕ Fin c) k) (hq : q ∈ N k n c (ρ + 1)) (hg : p.IsLoc F g q) :
    g ∈ flagN B.d := by
  obtain ⟨φ, hφ⟩ := exists_hom p F
  have hle : N k n c (ρ + 1) ≤ (flagN B.d).comap φ :=
    (Subgroup.closure_le _).2 fun x hx => mem_flagN_bes p B s FA F hF hx (hφ x)
  rw [isLoc_unique p hg (hφ q)]
  exact hle hq
end GlobalTheory.LocGrp
