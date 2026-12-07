-- Prove2me | solution 1 for GlobalTheory.FlagZ.nefFib_flDet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:57:15.131565+00:00
-- url     : https://prove2.me/submissions/e8065c68-c1d3-45b9-8b62-cd9a5911ad65

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Definitions.hex_05.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNefOnFibres
import Theorems.hex_9d.hex_84.Thm_GlobalTheory_FlagZ_iSup_nonzeroLocus_plSec
import Theorems.hex_74.hex_da.Thm_GlobalTheory_FlagZ_isArithVar_hasHh_unique
import Theorems.hex_0b.hex_34.Thm_GlobalTheory_TrueGeo_OfLattice_nefFib_of_isGenerated
import Theorems.hex_3d.hex_a0.Thm_GlobalTheory_isGenerated_of_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.Cartier
open GlobalTheory GlobalTheory.FlagZ
namespace GlobalTheory.FlagZ
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ) (τ : ι) (l : Fin (N + 1)),
    GlobalTheory.ArInt.NefFib (flDet τ l : GlobalTheory.HermLB (flStr ι N)) := by
  intro ι _ N τ l
  exact GlobalTheory.TrueGeo.OfLattice.nefFib_of_isGenerated (isArithVar_hasHh_unique ι N).1 _
    (GlobalTheory.isGenerated_of_finite _ (iSup_nonzeroLocus_plSec Prod.fst Prod.snd (τ, l)))
end GlobalTheory.FlagZ
