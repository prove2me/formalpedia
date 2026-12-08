-- Prove2me | Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
-- name    : Formalism_LocalToGlobal_Columns_ChainTopLawB
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T05:54:17.135403+00:00
-- url     : https://prove2.me/theorems/b16658b1-c011-51ee-88c1-085c6efdb810
-- title:
--   Chain Top Law B
-- statement:
--   Definitions and structural lemmas for Chain Top Law B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawB.lean

import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
def CtlPhiLaw : Prop :=
  ∀ (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
    (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k₀ rS t j n' n : ℕ),
    ((q : ℕ) : 𝓞 E) ∈ P.asIdeal → ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2 → 1 ≤ j → 0 < t →
    n' = k₀ + 2 * rS + 1 + (j - 1) * t → n = k₀ + 2 * rS + 1 + j * t →
    ∀ (γ : Sp E n ≃ₗ[E] Sp E n) (κ : Sp E n' ≃ₗ[E] Sp E n'),
      γ ∈ LocE.JGsym P q k₀ rS (k₀ + 2 * rS + 1) t n 0 → κ ∈ LocE.JGsym P q k₀ rS (k₀ + 2 * rS + 1) t n' 0 →
      ∀ x : HomE E (n' + 0) (n + 0),
        LocE.PhiGS (P := P) q ψ₀ χ k₀ rS (k₀ + 2 * rS + 1) t j 0 n' 0 n (γ.symm.toLinearMap ∘ₗ x ∘ₗ κ.toLinearMap) =
          LocE.lamGBS q ψ₀ χ k₀ (k₀ + 2 * rS + 1) t (j - 1) n' 0 κ.toLinearMap *
            (LocE.unitV (χ (j - 1)) (LinearEquiv.det κ : E))⁻¹ *
            (LocE.lamGBS q ψ₀ χ k₀ (k₀ + 2 * rS + 1) t j n 0 γ.toLinearMap)⁻¹ *
            LocE.unitV (χ (j - 1)) (LinearEquiv.det γ : E) *
            LocE.PhiGS (P := P) q ψ₀ χ k₀ rS (k₀ + 2 * rS + 1) t j 0 n' 0 n x
section Top
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Top
section TopMain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end TopMain
section Inst
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end Inst
end Formalism.L2.Col


