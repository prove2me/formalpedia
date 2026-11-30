-- Prove2me | Definitions.hex_79.hex_56.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerPlaces
-- name    : GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerPlaces
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:20:25.860797+00:00
-- url     : https://prove2.me/theorems/79564258-562c-4d45-9000-86df36532b3b
-- title:
--   Power Places
-- statement:
--   Definitions and structural lemmas for Power Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/PowerPlaces.lean

import Mathlib
import Definitions.hex_f4.hex_f0.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_HasEnoughRootsOfUnityOfRingHom
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_ec.hex_32.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh Module
  Filter IntermediateField AdeleBaseChange
namespace KummerIndex
section Radical
variable (K : Type*) [Field K] (p : ℕ)
def radicalGroup (y : Kˣ) : Subgroup Kˣ :=
  Subgroup.zpowers y ⊔ unitsPow K p
variable {K p}
theorem radicalClasses_radicalGroup (y : Kˣ) :
    radicalClasses K p (radicalGroup K p y) =
      Subgroup.zpowers (QuotientGroup.mk' (unitsPow K p) y) := by
  rw [radicalClasses, radicalGroup, Subgroup.map_sup, MonoidHom.map_zpowers,
    QuotientGroup.map_mk'_self, sup_bot_eq]
theorem natCard_radicalQuotient (y : Kˣ) :
    Nat.card (radicalGroup K p y ⧸ (unitsPow K p).subgroupOf (radicalGroup K p y)) =
      orderOf (QuotientGroup.mk' (unitsPow K p) y) := by
  rw [Nat.card_congr (radicalQuotientEquiv K p _).toEquiv, radicalClasses_radicalGroup,
    Nat.card_zpowers]
instance finite_radicalQuotient [NeZero p] (y : Kˣ) :
    Finite (radicalGroup K p y ⧸ (unitsPow K p).subgroupOf (radicalGroup K p y)) := by
  apply Nat.finite_of_card_ne_zero
  rw [natCard_radicalQuotient]
  exact (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
    ⟨p, NeZero.pos p, UnitsModPow.pow_eq_one _ _ _⟩)).ne'
variable [Fact p.Prime] [HasEnoughRootsOfUnity K p] (Ω : Type*) [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω]
end Radical
section Place
open SemiLocal
universe u
variable {K : Type u} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] [HasEnoughRootsOfUnity K p]
end Place
end KummerIndex
end GroundTheory.Global


