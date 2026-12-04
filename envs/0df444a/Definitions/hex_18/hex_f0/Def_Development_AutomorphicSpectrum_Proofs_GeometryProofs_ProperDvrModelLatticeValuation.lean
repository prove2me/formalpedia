-- Prove2me | Definitions.hex_18.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperDvrModelLatticeValuation
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperDvrModelLatticeValuation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T21:05:37.669823+00:00
-- url     : https://prove2.me/theorems/18f0796f-d8b5-57be-9edb-5293b0c1ebb5
-- title:
--   Proper Dvr Model Lattice Valuation
-- statement:
--   Definitions and structural lemmas for Proper Dvr Model Lattice Valuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperDvrModelLatticeValuation.lean

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_e8.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsConnectedZeroSetOfIsProperStatement
import Definitions.hex_58.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineDegreeSpecialFibreStatement
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Theorems.hex_1d.hex_cc.Thm_GroundTheory_Arith_Toric_IsRationalPolyhedral_fg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω]
def tr {A B : Subring Ω} (h : A = B) (N : Submodule B Ω) : Submodule A Ω where
  carrier := N
  add_mem' := N.add_mem
  zero_mem' := N.zero_mem
  smul_mem' := fun c _ hx => N.smul_mem ⟨c.1, h ▸ c.2⟩ hx
def push (ξ' : Spec (CommRingCat.of Ω) ⟶ X') (g : X' ⟶ X) (p : Cpt ξ') : Cpt (ξ' ≫ g) :=
  ⟨g p.1, p.2.map g.continuous⟩
variable {ξ' : Spec (CommRingCat.of Ω) ⟶ X'} {g : X' ⟶ X}
def pullL (hr : ∀ p, regAt ξ' p = regAt (ξ' ≫ g) (push ξ' g p)) (L : Lat (ξ' ≫ g) Ω) : Lat ξ' Ω :=
  fun p => tr (hr p) (L (push ξ' g p))
section
variable (hr : ∀ p, regAt ξ' p = regAt (ξ' ≫ g) (push ξ' g p)) {L : Lat (ξ' ≫ g) Ω}
include hr
end
def curvePush {ϖ l : Ω} (Γ : FibreCurve ξ' ϖ) (hz : ValAt (ξ' ≫ g) (Γ.η ≫ g) l 0) : FibreCurve (ξ' ≫ g) l where
  k := Γ.k
  κ := Γ.κ
  fg := Γ.fg
  trdeg := Γ.trdeg
  C := Γ.C
  w_pos := Γ.w_pos
  triv := Γ.triv
  all := Γ.all
  η := Γ.η ≫ g
  η_spec := hz.1
  η_zero := hz
  z := fun i => Γ.z i ≫ g
  z_gen := fun i => by rw [← Category.assoc, Γ.z_gen]
end GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd


