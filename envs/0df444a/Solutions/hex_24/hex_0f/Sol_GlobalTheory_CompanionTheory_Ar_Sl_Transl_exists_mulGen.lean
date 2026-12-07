-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Transl.exists_mulGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:23:28.434838+00:00
-- url     : https://prove2.me/submissions/d7ce8062-256b-42cf-8b86-af5ee73b4457

import Mathlib
import Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumMulFG
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_7b.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueLineBundleSectionStatement
import Definitions.hex_b5.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TheoremOfCubeSectionValueStatement
import Definitions.hex_f3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundlePullbackGeneratorStatement
import Definitions.hex_91.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteGroupSchemeSumExtensionStatement
import Definitions.hex_9b.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesIdentityPowerRelationStatement
import Definitions.hex_ec.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionFieldExtensionExists
import Theorems.hex_9c.hex_de.Thm_GlobalTheory_T_torsion_value_unique_base_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.Sl.Transl
theorem _root_.solution (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (N : ℕ) (hN : 1 ≤ N) :
    ∃ w : LB.Gen (LB.LinComb D.t.PP.L (K := Fin 2) ![((𝟙 D.t.G : D.t.G ⟶ D.t.G) ^ N).left, 𝟙 D.t.G.left] ![1, -((N : ℤ) ^ 2)]),
      w.IsGen := by
  obtain ⟨T, hT, -⟩ := (GlobalTheory.T.torsion_value_unique_base_change E H L D 1 th L (spMap (algebraMap (𝓞 L) L)) 1 N hN (one_pow N)).1
  obtain ⟨-, -, w, _, _, hw, -⟩ := hT
  exact ⟨w, hw⟩
end GlobalTheory.CompanionTheory.Ar.Sl.Transl
