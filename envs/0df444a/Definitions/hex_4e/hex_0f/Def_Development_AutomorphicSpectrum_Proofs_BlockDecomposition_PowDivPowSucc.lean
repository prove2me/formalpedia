-- Prove2me | Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowDivPowSucc
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowDivPowSucc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T10:43:16.409937+00:00
-- url     : https://prove2.me/theorems/4e0fbc43-4cb0-58d2-a304-78d782afa386
-- title:
--   Pow Div Pow Succ
-- statement:
--   Definitions and structural lemmas for Pow Div Pow Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowDivPowSucc.lean

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
namespace GlobalTheory.CompanionTheory.EtReduction
section Abstract
universe w u v
variable {R R₁ R₂ R₃ : Type} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing R₃] {C : Type u} [Category.{v} C]
end Abstract
variable {l : ℕ} [Fact l.Prime]
def lcCast {U : Type*} [TopologicalSpace U] {Q q : ℕ} (h : q ∣ Q) :
    LocallyConstant U (ZMod Q) →+ LocallyConstant U (ZMod q) where
  toFun f := f.map (ZMod.castHom h (ZMod q))
  map_zero' := by ext v; simp
  map_add' f g := by
    ext v
    exact map_add (ZMod.castHom h (ZMod q)) (f v) (g v)
variable {C : Type 1} [Category.{0} C]
def redMor (H : RIn l) (r : Roots l) (G : C ⥤ Test l) (n : ℕ) :
    Mor (probe H r G (n + 1)).L (probe H r G n).L (RingHom.id ℤ) where
  G := 𝟭 C
  τ c :=
    { toFun := lcCast (pow_dvd_pow l n.le_succ)
      map_add' := map_add _
      map_smul' := fun z x => (map_zsmul (lcCast (U := (probe H r G n).U c) (pow_dvd_pow l n.le_succ)) z x).trans rfl }
  nat φ x := rfl
end GlobalTheory.CompanionTheory.EtReduction
namespace GlobalTheory.CompanionTheory.EtReduction
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.CompanionTheory.EtReduction
namespace GlobalTheory.CompanionTheory.EtReduction
end GlobalTheory.CompanionTheory.EtReduction


