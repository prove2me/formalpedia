-- Prove2me | Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:58:02.246411+00:00
-- url     : https://prove2.me/theorems/399f0d50-8151-59d4-bc63-f258ef354a4f
-- title:
--   PGen On Fibres
-- statement:
--   Definitions and structural lemmas for PGen On Fibres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
section Homog
variable {R : Type} [CommRing R]
end Homog
def cmon (c : ∀ k, ι k) (e : K → ℕ) : MRing ι :=
  ∏ k, X ⟨k, c k⟩ ^ e k
section Chart
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω)
def FracData (c : ∀ k, ι k) (s : Ω) (a : K → ℤ) (e : K → ℕ) (F : MRing ι) : Prop :=
  ∃ d : K → ℕ, IsMultiHomog F d ∧ (∀ k, (d k : ℤ) = e k + a k) ∧ aeval y F = s * ∏ k, y ⟨k, c k⟩ ^ e k
end Chart
section Loc
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (S : Type) [CommRing S]
abbrev idealOver : Ideal (MRingOver S ι) :=
  (mCoordIdeal y).map (MvPolynomial.map (Int.castRingHom S))
def IsRep (T : Submonoid (MRingOver S ι)) (x : LocalizedModule T (MRingOver S ι ⧸ idealOver y S))
    (c : ∀ k, ι k) (s : Ω) (a : K → ℤ) : Prop :=
  ∃ e F, FracData y c s a e F ∧ ∃ h : MvPolynomial.map (Int.castRingHom S) (cmon c e) ∈ T,
    x = LocalizedModule.mk (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom S) F)) ⟨_, h⟩
variable {y S}
end Loc
section Cells
def cellChart (J : KH.Cell K ι 0) : ∀ k, ι k := fun k => (J.2.1 k).choose
variable (S : Type) [CommRing S]
variable {S}
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
end Cells
section Main
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {S : Type} [CommRing S]
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
variable (y S) in
open Classical in

def secCoch (s : Ω) (a : K → ℤ) : KH.CechC S ι (MRingOver S ι ⧸ idealOver y S) 0 := fun J =>
  if h : ∃ x, IsRep y S (KH.cellMon S J.1) x (cellChart J) s a then h.choose else 0
end Main
end GenOnFibres
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


