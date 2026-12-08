-- Prove2me | solution 2 for GlobalTheory.UPel.HT.Hecke.ProdGalois.grpSchemeSquareProductMap_eq_pullback_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:00:27.417475+00:00
-- url     : https://prove2.me/submissions/17f7e0fa-9874-43c8-be9e-f2cfb8068047

import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_b6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGaloisCoverGrpSchemeSquareProductMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Hecke.ProdGalois
variable {S : Scheme.{0}}
theorem solution {A A' : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj A'] [IsCommMonObj A'] (ψ : A ⟶ A') :
    sq2 ψ = pullback.map A.hom A.hom A'.hom A'.hom ψ.left ψ.left (𝟙 S) (by simp) (by simp) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
