-- Prove2me | solution 1 for GlobalTheory.LocGrp.local_groups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:38:54.715297+00:00
-- url     : https://prove2.me/submissions/55d7f782-29cb-4ac1-be85-5732e7fabc22

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_LocGrp_isLoc_unique
import Theorems.hex_52.hex_a5.Thm_GlobalTheory_LocGrp_isLoc_mul
import Theorems.hex_40.hex_7e.Thm_GlobalTheory_LocGrp_exists_of_supp
import Theorems.hex_1a.hex_0d.Thm_GlobalTheory_LocGrp_mem_jacGrp
import Theorems.hex_f3.hex_23.Thm_GlobalTheory_LocGrp_mem_besGrp
import Theorems.hex_5b.hex_84.Thm_GlobalTheory_LocMod_Witness_exists_isLoc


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
theorem _root_.solution : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k) , (∀ (S : HSp D) (Y : Type) [Fintype Y] [DecidableEq Y] (F : Frame k S.rank Y), (∀ gk : GL Y k, ∃! g, p.IsLoc F g gk) ∧ (∀ g, SuppAt p.e S g → ∃ gk, p.IsLoc F g gk) ∧ ∀ g gk h hk, p.IsLoc F g gk → p.IsLoc F h hk → p.IsLoc F (g * h) (gk * hk)) ∧ (∀ (n : Type) [Fintype n] [DecidableEq n] (c ρ : ℕ) (J : JacLev D ρ) (s hh : k) (F₀ : Frame k J.W₀.rank n) (F : Frame k J.W.rank (n ⊕ Fin c)), p.IsJacFrame J s hh F₀ F → ∀ g β q, q ∈ R k n c (ρ + 1) → p.IsLoc F g (colE c (ρ + 1) β * q) → g ∈ jacGrp J.d) ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (c ρ : ℕ) (B : BesLev D ρ) (s : k) (FA : Frame k B.A.rank n) (F : Frame k B.V.rank (n ⊕ Fin c)), p.IsBesFrame B s FA F → ∀ g q, q ∈ R k n c (ρ + 1) → p.IsLoc F g q → g ∈ besGrp B.d B.o :=
  fun _ _ _ _ _ _ p =>
    ⟨fun _ _ _ _ F => ⟨fun q => (Witness.exists_isLoc p F q).elim fun g hg => ⟨g, hg, fun _ h => isLoc_unique p h hg⟩,
      fun _ hg => exists_of_supp p F hg, fun _ _ _ _ hg hh => isLoc_mul p hg hh⟩,
    fun _ _ _ _ _ J s hh F₀ F hF g β q => mem_jacGrp p J s hh F₀ F hF g β q,
    fun _ _ _ _ _ B s FA F hF g q => mem_besGrp p B s FA F hF g q⟩
end GlobalTheory.LocGrp
