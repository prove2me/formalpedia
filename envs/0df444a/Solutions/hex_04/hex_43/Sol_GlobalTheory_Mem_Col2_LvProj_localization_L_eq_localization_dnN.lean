-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LvProj.localization_L_eq_localization_dnN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:30:17.154562+00:00
-- url     : https://prove2.me/submissions/d0a4b89b-f0d1-4a52-996f-b929542427fd

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_76.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionModPrimeLevelPrimeSmulEq
import Theorems.hex_10.hex_ba.Thm_Formalism_L2_Col_Deco_Ok_mem_L
import Theorems.hex_a5.hex_d1.Thm_Formalism_L2_Col_Deco_Ok_mem_locP_L
import Theorems.hex_e4.hex_65.Thm_Formalism_L2_Col_localization_le_of_le_localization
import Theorems.hex_77.hex_05.Thm_GlobalTheory_TestLat_WeylLocal_le_locP
import Theorems.hex_5a.hex_e8.Thm_GlobalTheory_TransLoc_localization_le_of_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LvProj
open GlobalTheory.LvT.Pts
open Formalism.HermitianLatticesTheory (localization₂ dual)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {d : Deco E n ST SG} {a : 𝓞 E}
namespace GlobalTheory.Mem.Col2.LvProj
theorem _root_.solution (hd : d.Ok) (P : ST) (hne : conjPrime₂ P.1 ≠ P.1) : localization₂ P.1.asIdeal d.L = localization₂ P.1.asIdeal (d.dnN P) := by
  rw [(hd.dnN_spec P hne).2.2.2]
  apply le_antisymm
  · refine localization_le_of_smul_mem (one_notMem P.1) fun x hx => ?_
    rw [one_smul]
    obtain ⟨h1, h2⟩ := (hd.mem_L x).1 hx
    exact (hd.mem_kerAt P x).2 ⟨h1, h2 P⟩
  · refine localization_le_of_le_localization _ fun x hx => ?_
    obtain ⟨h1, h2⟩ := (hd.mem_kerAt P x).1 hx
    exact (hd.mem_locP_L P x).2 ⟨le_locP _ _ h1, h2⟩
end GlobalTheory.Mem.Col2.LvProj
