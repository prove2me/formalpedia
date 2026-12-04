-- Prove2me | Definitions.hex_08.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainDesc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainDesc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:02.377491+00:00
-- url     : https://prove2.me/theorems/08be2548-68f7-516b-8808-2f0e96ae3bff
-- title:
--   Chain Desc
-- statement:
--   Definitions and structural lemmas for Chain Desc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/ChainDesc.lean

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
section Inj
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
variable {ι Γ : Type} [Group Γ]
variable {O : Type} [CommRing O] (Φ : Fr O Γ) (a : O →+* R)
end Inj
section Ev
variable {l : ℕ} [Fact l.Prime]
def Ev (p : Coef l → Prop) : Prop := ∃ c₁ : Coef l, ∀ c' : Coef l, c₁.O ≤ c'.O → p c'
variable (𝔞 : Amb l)
end Ev


