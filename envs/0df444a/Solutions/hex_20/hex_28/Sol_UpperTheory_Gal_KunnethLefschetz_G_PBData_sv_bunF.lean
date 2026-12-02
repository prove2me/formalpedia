-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.PBData.sv_bunF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:30.727475+00:00
-- url     : https://prove2.me/submissions/8d0cdf38-1b9d-4763-9a2d-7bfe258515bb

import Definitions.hex_76.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PBData
import Definitions.hex_6a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompOfCechPt
import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Theorems.hex_1e.hex_6b.Thm_UpperTheory_Gal_KunnethLefschetz_G_PBData_bunF_fst
import Theorems.hex_c0.hex_40.Thm_UpperTheory_Gal_KunnethLefschetz_G_PBData_bunF_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
open UpperTheory.Gal.KunnethLefschetz.G.PBData
variable {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d)
namespace UpperTheory.Gal.KunnethLefschetz.G.PBData
theorem _root_.solution {n : ℕ} {U : Scheme.{0}} (z : Sx (cech P.e) n U) (i : Fin (n + 1)) :
    P.sv (Sx.map P.bunF z) i = (pts P.e z i ≫ P.ρ, P.v (pts P.e z i)) := by
  refine Prod.ext ?_ ?_
  · change pts P.c (Sx.map (P.bunF ≫ pullback.fst P.bunV (PGL.pr d)) z) i = _
    rw [P.bunF_fst, P.pts_ρmap]
  · change (show Fin (n + 1) ⥤ Um d Γ(U, ⊤) from Sx.map (P.bunF ≫ pullback.snd P.bunV (PGL.pr d)) z).obj i = _
    rw [P.bunF_snd]
    rfl
end UpperTheory.Gal.KunnethLefschetz.G.PBData
