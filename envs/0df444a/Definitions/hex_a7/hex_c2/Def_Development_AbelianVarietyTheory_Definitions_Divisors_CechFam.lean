-- Prove2me | Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:35.188782+00:00
-- url     : https://prove2.me/theorems/a7c27c25-b458-55a5-a8b9-a7d91aec244e
-- title:
--   Cech Fam
-- statement:
--   Definitions and structural lemmas for Cech Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CechFam.lean

import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_bc.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFlatLift
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open GlobalTheory.Cartier
namespace GlobalTheory.LogDR
variable {X : Scheme.{0}} [IsIntegral X]
def inter {ι : Type} (U : ι → X.Opens) (s : Finset ι) : X.Opens := s.inf U
def cechFam {C : Type} {E : C → CartierDiv X} {n : ℕ} {ι : Type} (𝒜 : SncAtlas E n ι) (G : CartierDiv X)
    (a : ℕ) : Finset ι → AddSubgroup (abelian₂ X.functionField) :=
  fun s => logSec (suppAll E) G a (inter 𝒜.U s)
def Decomp (p : ℕ) {C : Type} [Fintype C] {E : C → CartierDiv X} {n : ℕ} {ι : Type} [LinearOrder ι]
    (𝒜 : SncAtlas E n ι) : Prop :=
  ∀ (G : CartierDiv X) (r : C → ℕ), (∀ c, r c < p) → ∀ a b : ℕ,
    DI.HypZero (extD X.functionField) (fun q => cechFam 𝒜 (p • G + ∑ c, r c • E c) q) (a + b) →
      DI.CechZero (cechFam 𝒜 G a) b
end GlobalTheory.LogDR


