-- Prove2me | solution 1 for Formalism.IndefR.Seed.initial_data_of_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:09:10.323909+00:00
-- url     : https://prove2.me/submissions/c156cef2-897a-4b42-8a1d-7a9ea25a5202

import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_06.hex_55.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_InitialDataUntwistedOfModelChoice
import Theorems.hex_fd.hex_c6.Thm_Formalism_IndefR_Seed_seed3Psi_of_at
import Theorems.hex_03.hex_d2.Thm_Formalism_IndefR_Seed_initial_data_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Seed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace Formalism.IndefR.Seed
theorem _root_.solution (L : LevCh D T) (F : Face3 D A3) (hL : L.Is A3.A.μ0) (hT : TupAt A3 L) (hG : GrpAt A3 L F) (hB : BrgAt A3 L)
    (hY : ModY D) (hW : ModW (D := D) (sg0 D A3.A)) (hθ : Eqv.InfFamExists D) (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1))
    (hV : VPos D) : Seed3Psi D A3 Ks F ψ :=
  seed3Psi_of_at (initial_data_at L F hL hT hG hB hY hW hθ ψ hψ hV)
end Formalism.IndefR.Seed
