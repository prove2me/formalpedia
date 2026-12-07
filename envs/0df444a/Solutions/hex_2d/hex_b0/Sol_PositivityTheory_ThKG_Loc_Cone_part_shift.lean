-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.part_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:20:25.632416+00:00
-- url     : https://prove2.me/submissions/73de9982-6723-4057-97fb-42f2b99cc5fa

import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_dd.hex_68.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchSlice
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PureSt
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_a0.hex_3c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ActsRhoFin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution {B : Base F E} {n₁ d₁ : ℕ} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {M : Model σ X W} {M₁ : Model σ X₁ W₁} {H H' e u}
    (h : Cfg B M M₁ H H' e u) {a : AF F} (ha : a * a = a) {l l' : (AE F E)ˣ} (hl : IsPart a l l') : a • u l' = a • u l := by
  have e0 : a * (1 - a) = 0 := by rw [mul_sub, mul_one, ha, sub_self]
  have e1 : a • (l' : AE F E) = a • (l : AE F E) := by rw [hl, smul_add, smul_smul, smul_smul, ha, e0, zero_smul, add_zero]
  rcases h.ev with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [shiftA, shiftA, ← smul_assoc, ← smul_assoc, e1]
  · rw [shiftB, shiftB, ← smul_assoc, ← smul_assoc, ← map_smul, ← map_smul, e1]
end PositivityTheory.ThKG.Loc.Cone
