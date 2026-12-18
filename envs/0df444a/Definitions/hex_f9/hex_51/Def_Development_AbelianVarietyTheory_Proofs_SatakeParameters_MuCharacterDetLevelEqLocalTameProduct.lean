-- Prove2me | Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:32:28.363205+00:00
-- url     : https://prove2.me/theorems/f951ae52-e19d-523b-9b2c-e4ce8204b592
-- title:
--   Mu Character Det Level Eq Local Tame Product
-- statement:
--   Definitions and structural lemmas for Mu Character Det Level Eq Local Tame Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MuCharacterDetLevelEqLocalTameProduct.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Definitions.hex_b4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DetIntOfLevel
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevMuDet
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv Formalism.L2.Host
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F) in

def partAf (y : (AfE F E)ˣ) (S : Finset (HeightOneSpectrum (𝓞 E))) : (AfE F E)ˣ := finAf F E (part (toIdl F E y) S)
end General
section Columns
open GlobalTheory.NormOneUnit
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end Columns
section Host
open Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Fields} (s : Seam D X)
variable {s} (ι : AfE X.F X.E ≃+* AfE D.host.F D.host.E) (hrat : ∀ x : X.E, ι (x ⊗ₜ[X.F] 1) = s.iE x ⊗ₜ[D.host.F] 1)
  (hint : ∀ y, ι y ∈ RInt D.host.F D.host.E ↔ y ∈ RInt X.F X.E)
include hrat hint
end Host
end GlobalTheory.LevMuDet
end


