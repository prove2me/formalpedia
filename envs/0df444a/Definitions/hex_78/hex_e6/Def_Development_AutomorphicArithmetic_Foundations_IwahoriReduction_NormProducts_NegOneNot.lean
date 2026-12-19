-- Prove2me | Definitions.hex_78.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_NegOneNot
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_NegOneNot
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T18:56:54.023537+00:00
-- url     : https://prove2.me/theorems/78e6abcd-ab44-5ca5-9558-67a534580f3f
-- title:
--   Neg One Not
-- statement:
--   Definitions and structural lemmas for Neg One Not, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/NegOneNot.lean

import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_86.hex_38.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_ProdEqNorm
import Definitions.hex_c5.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_EvalSmulCong
import Definitions.hex_df.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_CauchyFar
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial
open scoped Matrix MatrixGroups
section
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
def St (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N w : ℕ) (lam : Fin 2 → ℤ) (n : ℕ) (t : X.Fn l) : Prop :=
  ∃ (H : Subgroup SL(2, ℤ)) (M : ℕ) (ι : Type) (_ : Fintype ι) (γ : ι → SL(2, ℤ)) (a : X.Kˣ) (x : X.Khat l),
    0 < M ∧ CongruenceSubgroup.Gamma M ≤ H ∧ H ≤ Gam N l ⊓ CongruenceSubgroup.Gamma (l ^ n) ∧ IsTr H (Gam N l) γ ∧
      LUnH X H (l ^ n) (a : X.K) ∧ Rep X l n a x ∧ t = trH X l w γ lam x
end


