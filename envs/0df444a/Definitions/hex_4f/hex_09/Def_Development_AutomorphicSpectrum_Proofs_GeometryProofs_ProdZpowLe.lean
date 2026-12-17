-- Prove2me | Definitions.hex_4f.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdZpowLe
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdZpowLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:03:49.7236+00:00
-- url     : https://prove2.me/theorems/4f09d88a-a176-5d07-a8dd-f9c0712c499b
-- title:
--   Prod Zpow Le
-- statement:
--   Definitions and structural lemmas for Prod Zpow Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProdZpowLe.lean

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_7b.hex_7e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntMemModelSmall
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Plug.FinTr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {S : Finset ℕ} {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y S RM Fx} {Fr : Small.GenFrame Or} {h : GenFrEx Xo c} {Z : Comp Xo c}
def phiAlg (Rd : Reading Fr h Z) : letI := Small.cstAlg Or; Om Z →ₐ[c.F] RM.Ω :=
  letI := Small.cstAlg Or
  { Rd.φ with commutes' := fun a => Rd.φ_cst a }
def Linked (Rd : Reading Fr h Z) : Prop :=
  letI := Small.cstAlg Or
  ∃ (w : FrPt Xo c RM.Ω) (t : Ix Dw → RM.Ωˣ), FrMap (phiAlg Rd) (genFr h Z) w ∧ FrBor t w Fr.y₀
def RegAt (h : GenFrEx Xo c) (Z : Comp Xo c) {L : Type} [Field L] (io : c.F →+* L) (A : Subring (Om Z))
    (ev : A →+* L) (y : letI := io.toAlgebra; FrPt Xo c L) : Prop :=
  letI := io.toAlgebra
  (∀ a : c.F, ∃ ha : algebraMap c.F (Om Z) a ∈ A, ev ⟨_, ha⟩ = io a) ∧
  ∃ (q : TRing c.F) (φ : q.R →ₐ[c.F] Om Z) (ψ : q.R →ₐ[c.F] L) (yq : FrPt Xo c q.R) (z : FrPt Xo c L)
    (t : Ix Dw → Lˣ), FrMap φ yq (genFr h Z) ∧ FrMap ψ yq z ∧ (∀ r, ∃ hr : φ r ∈ A, ψ r = ev ⟨φ r, hr⟩) ∧ FrBor t z y
end GlobalTheory.CompanionTheory.Ar.Plug.FinTr
namespace GlobalTheory.CompanionTheory.Ar.Plug.FinTr
end GlobalTheory.CompanionTheory.Ar.Plug.FinTr


