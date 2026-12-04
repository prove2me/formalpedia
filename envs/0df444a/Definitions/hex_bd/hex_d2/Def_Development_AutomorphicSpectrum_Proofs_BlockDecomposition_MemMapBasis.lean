-- Prove2me | Definitions.hex_bd.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMapBasis
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMapBasis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:34:34.781582+00:00
-- url     : https://prove2.me/theorems/bdd2c70c-df55-59d1-98fb-9875e8f52740
-- title:
--   Mem Map Basis
-- statement:
--   Definitions and structural lemmas for Mem Map Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemMapBasis.lean

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Definitions.hex_5a.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemSpanOfEtale
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubSubSmulEqZeroOfSmulEqZero
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_0c.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastIsUnit
import Definitions.hex_55.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftToThickening
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_57.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLiftStatement
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
namespace GlobalTheory.CompanionTheory.TowerNI
section Abs
variable {b : Base} {L : b.Fun} {Λ₀ : Type} [CommRing Λ₀] (c : Λ₀ →+* b.R)
noncomputable def eE {T₁ T₂ : Thick L} (f : T₁ ⟶ T₂) {ι E : Type} [CommRing E] [Algebra T₁.B E]
    (bb : Module.Basis ι T₁.B E) (e₀ : E →+* T₂.B) (he₀ : Function.Bijective e₀)
    (hθ : ∀ z, e₀ (algebraMap T₁.B E z) = Thick.Hom.φ f z) :
    (ι →₀ (OM L c).obj T₁) ≃ₗ[Λ₀] (OM L c).obj T₂ :=
  { (bb.repr.symm.toAddEquiv.trans (AddEquiv.ofBijective e₀ he₀) : (ι →₀ T₁.B) ≃+ T₂.B) with
    map_smul' := fun a z => by
      let z' : ι →₀ T₁.B := z
      have h1 : (show ι →₀ T₁.B from a • z) = T₁.i (c a) • z' := Finsupp.ext fun _ => rfl
      show e₀ (bb.repr.symm (show ι →₀ T₁.B from a • z)) = T₂.i (c a) * e₀ (bb.repr.symm z')
      rw [h1, map_smul, Algebra.smul_def, map_mul, hθ, Thick.Hom.comm f] }
end Abs
section Abs2
variable {b : Base} {L : b.Fun} {Λ₀ : Type} [CommRing Λ₀] (c : Λ₀ →+* b.R)
end Abs2
section Lift
variable {O : Type} [CommRing O] {F : Fn O} {d : ℕ} (s : F.Small d) {b : Base} (ht : b.t = 1)
  {κ : O →+* b.R ⧸ b.I} (𝓛 : Lift s.a (fun k => (s.T k : s.R)) b.R b.I κ)
  (δ : DividedPowers (b.I.map 𝓛.i)) (hδ : IsDPMorphism b.γ δ 𝓛.i) (hp : b.p ≠ 0)
  (hn : IsNilpotent (b.p : b.R))
end Lift
section Tower
variable {l : ℕ} [Fact l.Prime]
end Tower
end GlobalTheory.CompanionTheory.TowerNI


