-- Prove2me | Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
-- name    : Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:04:41.135836+00:00
-- url     : https://prove2.me/theorems/314ad1c6-0da9-5803-bc38-1c7386235303
-- title:
--   Colmez LT
-- statement:
--   Definitions and structural lemmas for Colmez LT, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/WeilDeligneCrystalline/ColmezLT.lean

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
namespace GlobalTheory.PZ
def ColmezLT : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ (K : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ) (π : ↥(OL K)) (z : ℕ → Om l), LTData K χ π z →
      IsCrys (P.PD K) (lineRep (K := K) (LL := K) χ⁻¹) ∧
      ∃ e ∈ Dcris (P.PD K) (lineRep (K := K) (LL := K) χ⁻¹),
        Submodule.span ↥K.1 (Set.range fun c : ↥(K0 K) =>
            mulVB (Qp := ℚ_[l]) (K₀ := ↥(K0 K)) (B := P.R.B) (LL := ↥K.1) (V := Fin 1 → ↥K.1) c e) =
          Dcris (P.PD K) (lineRep (K := K) (LL := K) χ⁻¹) ∧
        (φVB (P.PD K) (LL := ↥K.1) (V := Fin 1 → ↥K.1) ^ Module.finrank ℚ_[l] ↥(K0 K)) e = ((π : ↥K.1)) • e
end GlobalTheory.PZ
end


