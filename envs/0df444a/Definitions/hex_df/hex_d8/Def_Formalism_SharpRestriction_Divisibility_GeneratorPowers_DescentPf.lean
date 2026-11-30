-- Prove2me | Definitions.hex_df.hex_d8.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_DescentPf
-- name    : Formalism_SharpRestriction_Divisibility_GeneratorPowers_DescentPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:36:03.603356+00:00
-- url     : https://prove2.me/theorems/dfd85cb6-ad68-4c6a-b933-6c73fc4ff444
-- title:
--   Descent Pf
-- statement:
--   Definitions and structural lemmas for Descent Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/DescentPf.lean

import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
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
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.DescentPf
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
section Gen
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
section Jet
variable {k : Type} [CommRing k] {n : ℕ}
def AgreeTo (N : ℕ) (g g' : PS k n d) : Prop :=
  ∀ e : Fin n × Fin d →₀ ℕ, e.degree ≤ N → MvPowerSeries.coeff e g = MvPowerSeries.coeff e g'
end Jet
section Lin
variable {k : Type} [CommRing k] {n : ℕ}
def DofNL (F : Fin d → PS k 2 d) (b : Fin n) (u : Fin d → k) : PS k n d →ₗ[k] PS k n d where
  toFun := DofN F b u
  map_add' := by
    intro x y
    simp only [DofN, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [DofN, Derivation.map_smul, RingHom.id_apply, Finset.smul_sum, mul_smul_comm]
end Lin
end Gen
section Asm
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
end Asm
section Main
open ReciprocityTheory.ChartRestriction.G.TB Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
end Main
end Formalism.MainNotions.ModuliIntegralCharts.H1.DescentPf


