-- Prove2me | Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T12:34:37.477175+00:00
-- url     : https://prove2.me/theorems/be68249e-beb6-5204-9991-7b8f2e367640
-- title:
--   Exists Half Of Base Pins
-- statement:
--   Definitions and structural lemmas for Exists Half Of Base Pins, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHalfOfBasePins.lean

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.FWT Formalism.L2.Pj Formalism.L2.Pj.LPb ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
namespace GlobalTheory.CoverHalf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (D) in
open Classical in

def coverHalf (Q : Finset (Pl D.host.E)) : Ideal (𝓞 D.host.E) :=
  ∏ 𝔭 ∈ Q.image (fun PP => PP.under (𝓞 D.host.K)), 𝔭.asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))
def IsCoverLevel {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (l : Level H) (pd : ℕ)
    (I : Ideal (𝓞 E)) (l₂ : Level H) : Prop :=
  l.Dvd l₂ ∧ l₂.M = l.M * pd ∧ Nat.Coprime pd l.M ∧ l₂.Mb = l.Mb * I ∧
    I ⊔ I.map (H.bar : 𝓞 E →+* 𝓞 E) = ⊤ ∧ l₂.A = 1
def Oriented {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (l : Level H)
    (pb : Fin 2 → 𝓞 E) : Prop :=
  pb 0 * pb 1 ∈ l.Mb
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
end GlobalTheory.CoverHalf


