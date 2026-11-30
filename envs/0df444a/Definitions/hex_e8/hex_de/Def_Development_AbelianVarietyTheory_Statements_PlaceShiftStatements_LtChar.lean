-- Prove2me | Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:07:53.628995+00:00
-- url     : https://prove2.me/theorems/e8de8854-58ca-5376-adab-271d72220cc7
-- title:
--   Lt Char
-- statement:
--   Definitions and structural lemmas for Lt Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/LtChar.lean

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PZ
namespace GlobalTheory.PMC
variable {l : ℕ} [Fact l.Prime]
def ltChar {K LL : FinExt l} (τ₀ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (χ : ↥(GK K) →* (↥K.1)ˣ) : ↥(GK K) →* (↥LL.1)ˣ :=
  (Units.map (τ₀ : ↥K.1 →+* ↥LL.1).toMonoidHom).comp χ
open Classical in

def LTLoc : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ (K LL : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ) (π : ↥(OL K)) (z : ℕ → Om l), LTData K χ π z →
    ∀ τ₀ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1,
      IsCrys (P.PD K) (lineRep (K := K) (LL := LL) (ltChar τ₀ χ)) ∧
      (∀ x ∈ Dcris (P.PD K) (lineRep (K := K) (LL := LL) (ltChar τ₀ χ)),
        (φVB (P.PD K) (LL := ↥LL.1) (V := Fin 1 → ↥LL.1) ^ Module.finrank ℚ_[l] ↥(K0 K)) x =
          (τ₀ (π : ↥K.1))⁻¹ • x) ∧
      ∀ (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (b : ℤ),
        multV (P.PD K) (lineRep (K := K) (LL := LL) (ltChar τ₀ χ)) τ b = if b = (if τ = τ₀ then -1 else 0) then 1 else 0
end GlobalTheory.PMC
end


