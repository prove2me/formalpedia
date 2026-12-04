-- Prove2me | Definitions.hex_09.hex_b7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocI
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NDLocI
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T15:41:29.792856+00:00
-- url     : https://prove2.me/theorems/09b7a9fd-02a7-5417-a848-fa831a092436
-- title:
--   NDLoc I
-- statement:
--   Definitions and structural lemmas for NDLoc I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocI.lean

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_d9.hex_ce.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrPkgNonempty
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH
import Theorems.hex_ae.hex_15.Thm_P2M_Formalism_BasicNotions_Examples__LB_exists_embAt_8f0e67d1d296
import Theorems.hex_d9.hex_a7.Thm_P2M_Formalism_BasicNotions_Examples__LB_norm_toC_b3fd3ce1b283
import Theorems.hex_c3.hex_84.Thm_P2M_Formalism_BasicNotions_Examples__LB_toC_injective_798127f4eebf
import Theorems.hex_e3.hex_c6.Thm_P2M_Formalism_BasicNotions_Examples__Ur_mem_max_50fcbf5845d8
import Theorems.hex_1e.hex_ff.Thm_P2M_Formalism_BasicNotions_Examples__urPkg_nonempty_202a26fd0150

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc LB
namespace TwB
section Settings
variable (F : Type) [Field F] [NumberField F]
abbrev TwT : Type :=
  Σ l : Nat.Primes, {w : HeightOneSpectrum (𝓞 F) // (((l : ℕ) : ℕ) : 𝓞 F) ∈ w.asIdeal}
instance (i : TwT F) : Fact ((i.1 : ℕ)).Prime := ⟨i.1.2⟩
def phi (i : TwT F) : F →+* PadicAlgCl (i.1 : ℕ) := (exists_embAt i.2.1 i.2.2).choose
end Settings
section OneLL
variable {l : ℕ} [hl : Fact l.Prime] {F : Type} [Field F] (LL : FinExt l) (φ : F →+* PadicAlgCl l)
  (hφ : ∀ x, φ x ∈ LL.1)
def phiL : F →+* ↥LL.1 := φ.codRestrict LL.1.toSubfield hφ
def embF : F →+* FractionRing ↥(OL LL) := (toFrac LL).comp (phiL LL φ hφ)
def pkg : UrPkg l ↥(OL LL) :=
  (urPkg_nonempty l ↥(OL LL) (toC LL) (toC_injective LL)
    (fun x => (norm_toC LL x).le.trans (nrm_le LL x))
    (fun x hx => by rw [norm_toC]; exact (mem_max LL x).mp hx)).some
end OneLL
end TwB
end Formalism.BasicNotions.Examples₂


