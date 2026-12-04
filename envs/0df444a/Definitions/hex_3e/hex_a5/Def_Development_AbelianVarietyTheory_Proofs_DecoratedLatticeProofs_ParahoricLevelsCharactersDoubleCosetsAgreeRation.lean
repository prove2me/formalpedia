-- Prove2me | Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:49:00.211893+00:00
-- url     : https://prove2.me/theorems/3ea5ee09-134a-5675-86e4-d101ac2929aa
-- title:
--   Parahoric Levels Characters Double Cosets Agree Ration
-- statement:
--   Definitions and structural lemmas for Parahoric Levels Characters Double Cosets Agree Ration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ParahoricLevelsCharactersDoubleCosetsAgreeRation.lean

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Theorems.hex_ca.hex_d2.Thm_GlobalTheory_SymBridge_toLoc_comp_square
import Theorems.hex_97.hex_ce.Thm_GlobalTheory_SymBridge_toLoc_id_square
import Theorems.hex_95.hex_d1.Thm_GlobalTheory_SymSupport_mem_R_of_inR
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
namespace GlobalTheory.TwBridge.Lev
section Plain
variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
end Plain
section Rat
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {A : Type} [Fintype A] [DecidableEq A] {n c : ℕ} {pos : A → ℕ}
def phi {B : Type} [Fintype B] [DecidableEq B] {N : ℕ} (e : B ≃ Fin N) : ((Fin N → E) ≃ₗ[E] (Fin N → E)) →* GL B k :=
  MonoidHom.toHomUnits
    { toFun := fun γ => toLoc ι e e γ.toLinearMap
      map_one' := GlobalTheory.SymBridge.toLoc_id_square ι e
      map_mul' := fun a b => GlobalTheory.SymBridge.toLoc_comp_square ι e a.toLinearMap b.toLinearMap }
end Rat
section Dense
variable {E k : Type} [Field E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : E →+* k)
  {B : Type} [Fintype B] [DecidableEq B]
end Dense
section Lat
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
variable (P q) in

def Par (kj n c : ℕ) (κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)) : Prop :=
  (∀ l l', IntAt P (κ (Pi.single l' 1) l)) ∧ ∀ l l' : Fin (n + c), (kj ≤ l.1 ∧ l.1 < n) → ¬ (kj ≤ l'.1 ∧ l'.1 < n) →
    IntAt P (κ (Pi.single l' 1) l / (q : E))
end Lat
section Level
variable {E k : Type} [Field E] [NumberField E] [StarRing E] [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ} {κ τ j c s n : ℕ}
end Level
end GlobalTheory.TwBridge.Lev


