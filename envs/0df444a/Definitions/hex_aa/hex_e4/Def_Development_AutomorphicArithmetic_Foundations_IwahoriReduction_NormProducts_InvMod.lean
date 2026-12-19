-- Prove2me | Definitions.hex_aa.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_InvMod
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_InvMod
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T16:49:15.779223+00:00
-- url     : https://prove2.me/theorems/aae46121-339f-52ce-803f-736702f750b1
-- title:
--   Inv Mod
-- statement:
--   Definitions and structural lemmas for Inv Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/InvMod.lean

import Mathlib
import Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaTW
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4
namespace UpperTheory.Kd.K4
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
def LUn (X : Tower Ω ε) (M m : ℕ) (f : X.K) : Prop :=
  f ≠ 0 ∧ f ∈ topL X M ∧ ∀ W : ValuationSubring X.K, X.OverY W → ∃ c ∈ topL X M, c ≠ 0 ∧ W.valuation (f / c ^ m) = 1
def InvMod (X : Tower Ω ε) (M m : ℕ) (a : X.Kˣ) : Prop :=
  ∀ γ ∈ CongruenceSubgroup.Gamma M, ∃ h : X.Kˣ, X.sl (ofSL γ) (a : X.K) = a * (h : X.K) ^ m
open Classical in

def img (Γ : Subgroup SL(2, ℤ)) (M : ℕ) [NeZero M] : Finset SL(2, ZMod M) :=
  Finset.univ.filter fun γ => γ ∈ Γ.map (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)))
def trM (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N M w : ℕ) [NeZero M] (g : SL(2, ℤ)) (a : X.Khat l) : X.Fn l :=
  ∑ γ ∈ img (Gam N l) M, X.act l ((g * liftSL M γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) fun u => (u 0) ^ w • a
def nrM (X : Tower Ω ε) (M M' : ℕ) [NeZero M'] (f : X.K) : X.K :=
  ∏ γ ∈ img (CongruenceSubgroup.Gamma M) M', X.sl (ofSL (liftSL M' γ)) f
def CgF (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n : ℕ) (a b : X.Fn l) : Prop :=
  ∀ u, AdicCompletion.eval (idl l) (X.Kl l) n (a u - b u) = 0
def Rep (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n : ℕ) (a : X.Kˣ) (x : X.Khat l) : Prop :=
  AdicCompletion.eval (idl l) (X.Kl l) n x = X.cls l n a
def PolMod (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (w n : ℕ) (t : X.Fn l) : Prop :=
  ∃ c : Fin (w + 1) → X.Khat l, (∀ i, ∃ f ∈ X.Un (l ^ n), Rep X l n f (c i)) ∧
    ∀ u, t u = ∑ i : Fin (w + 1), (u 0 ^ (i : ℕ) * u 1 ^ (w - (i : ℕ))) • c i
end UpperTheory.Kd.K4
end


