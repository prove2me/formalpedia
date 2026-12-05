-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension.actsAs_of_resG
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:27:29.607926+00:00
-- url     : https://prove2.me/submissions/6f653c0d-56a6-48eb-ac77-7fc0e2665301

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_69.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SplitPlaceExtension
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
namespace PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
section Tower
variable {E M Ω : Type} [Field E] [NumberField E] [Field M] [NumberField M] [Field Ω]
  [Algebra E M] [Algebra E Ω] [Algebra M Ω] [IsScalarTower E M Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {w' : HeightOneSpectrum (𝓞 M)}
private theorem portHelper1b0609016a23 {τ : G M Ω} (hτ : resG E τ ∈ Dec (F := E) A) : τ ∈ Dec (F := M) A := by
  have h1 : resG E τ • A = A := hτ
  show τ • A = A
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  conv_rhs => rw [← h1]
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  rfl
end Tower
end PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
variable {E M Ω : Type} [Field E] [NumberField E] [Field M] [NumberField M] [Field Ω]
  [Algebra E M] [Algebra E Ω] [Algebra M Ω] [IsScalarTower E M Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {w' : HeightOneSpectrum (𝓞 M)}

theorem solution {τ : G M Ω} {q a b : ℕ} (hτ : ActsAs A q (resG E τ) a b) : ActsAs A q τ a b := ⟨PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension.portHelper1b0609016a23 hτ.1, fun x hx => hτ.2 x hx⟩
