-- Prove2me | Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:56:37.707984+00:00
-- url     : https://prove2.me/theorems/ea740339-eb54-4751-bcf7-e33c2e5d4a75
-- title:
--   Partition Extend By Zero Antitone
-- statement:
--   Definitions and structural lemmas for Partition Extend By Zero Antitone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PartitionExtendByZeroAntitone.lean

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_4a.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EmbKCoe
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
instance instCMHost (D : D7) : IsCMField D.host.E := D.host.isCMField_hostE
def InR (D : D7) (j : ℕ) : Prop := 1 ≤ j ∧ j ≤ D.R.m
structure Par (D : D7) : Type 1 where
  H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E
  l : Level H
  c : Coeff l
  Dw : ℕ → Datum H
  Xo : ∀ j, Moduli (Dw j) l
  eO : 𝓞 c.F ≃+* D.what₂.O
variable {D : D7}
def IsDatW (D : D7) {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} (j : ℕ) (Dw : Datum H) : Prop :=
  letI := D.host.cmStar
  Dw.p = (D.R.sigW j).1 ∧ Dw.q = (D.R.sigW j).2 ∧
  ∃ (φ : Dw.La →ₗ[𝓞 D.host.E] (D.sp.W j).V) (ε : ℤˣ), Function.Injective φ ∧
    LinearMap.range φ = Submodule.span (𝓞 D.host.E)
      {v | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ x ∈ (D.sp.W j).L0, v = a • x} ∧
    ∀ x y, ((Dw.EF x y : ℤ) : ℚ) =
      ((ε : ℤ) : ℚ) * Algebra.trace ℚ D.host.E (D.host.xi0 * (D.sp.W j).hT (φ x) (φ y))
namespace Par
variable (Q : Par D)
abbrev K : Type := Q.c.F
def PinHost : Prop :=
  Q.H.d = D.host.d ∧ (Q.H.rt : D.host.E) = D.host.sqrtMinusD ∧ Q.H.rt0 = D.host.φ₀ D.host.sqrtMinusD ∧
    ∀ t : D.what₂.Tau, DV.tauEmb D t (Q.H.rt : D.host.E) = Q.H.rt0
def PinLevel : Prop := Q.l.M = D.host.g 0 * D.host.g 1 ∧ Q.l.A = 1
def PinField : Prop := ∀ x : 𝓞 Q.c.F, D.what₂.embLL (D.what₂.OtoLL (Q.eO x)) = ((x : Q.c.F) : ℂ)
def PinDat : Prop := ∀ j, InR D j → IsDatW D j (Q.Dw j)
def Pins : Prop := Q.PinHost ∧ Q.PinLevel ∧ Q.PinField ∧ Q.PinDat
end Par
def ext0 {p : ℕ} (f : Fin p → ℕ) (i : ℕ) : ℕ := if h : i < p then f ⟨i, h⟩ else 0
open Classical in

def wtA {j : ℕ} (w : WeightFamilies.Wt D j) (x : (D.host.E →+* ℂ) × ℕ) : ℕ :=
  ∑ t : D.what₂.Tau, ((if x.1 = DV.tauEmb D t then ext0 (w.aP t) x.2 else 0) +
    if x.1 = conjEmb (DV.tauEmb D t) then ext0 (w.aM t) x.2 else 0)
end Formalism.L2.Pj


