-- Prove2me | Definitions.hex_fd.hex_2d.Def_BombieriLangHypersurface_Arithmetic_DivisorialModels_OneHypersurface
-- name    : BombieriLangHypersurface_Arithmetic_DivisorialModels_OneHypersurface
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:29.5224+00:00
-- url     : https://prove2.me/theorems/fd2d2855-9cc5-5b96-a161-23262e94c3af
-- title:
--   One-hypersurface statement for divisorial models
-- statement:
--   A Prop parametrized by a bound $G$ with a universally quantified statement over number fields, projective varieties, sized data and forms, concerning hypersurface behaviour of divisorial models.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:124

import Mathlib
import Definitions.hex_52.hex_1d.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_IsPoint
import Definitions.hex_75.hex_6a.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_instCharZeroSubtypeFracFieldMemIntermediateFieldFunctionField
import Definitions.hex_a6.hex_b9.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_indeterminateValues
import Definitions.hex_e5.hex_7f.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_AlgOfSize
import Definitions.hex_23.hex_46.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_QuotOfSize
import Definitions.hex_0f.hex_7c.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_BigDivisorial

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface
namespace Arithmetic.DivisorialModels
open NumberField Module MvPolynomial Arithmetic.VojtaInequality Arithmetic.VojtaInequality.SchemeSetting

def OneHypersurface (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionField),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, Common.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g t (w o)) →
      (∀ i, Common.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize g w (f i)) → Common.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial k m t f → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        Common.Arithmetic.VojtaInequality.EffectiveForm.Bounded (2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (d * G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x Ψ = 0


