-- Prove2me | Definitions.hex_c4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelsTopRowSym
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelsTopRowSym
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:20:06.112035+00:00
-- url     : https://prove2.me/theorems/c4a892ab-34ce-5398-8be2-5a302f820861
-- title:
--   Levels Top Row Sym
-- statement:
--   Definitions and structural lemmas for Levels Top Row Sym, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelsTopRowSym.lean

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemHJsymIffJSymG
import Definitions.hex_dd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoarseLast
import Definitions.hex_da.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamJsymRead
import Theorems.hex_81.hex_ab.Thm_Formalism_L2_Forms_rSym_rSD
import Theorems.hex_e6.hex_b1.Thm_GlobalTheory_Mem_Col2_ColIn_twistPrimes_reference_tuple_eq_empty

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
namespace GlobalTheory.Mem.Col2.TypeLev
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
def badB (B : Base) : Set (HeightOneSpectrum (𝓞 B.host.F)) :=
  {v | (B.host.g 0 : 𝓞 B.host.F) ∈ v.asIdeal ∨ (B.host.g 1 : 𝓞 B.host.F) ∈ v.asIdeal}
local instance isEmpty_Q : IsEmpty (I.Q I.mu0) := by rw [I.twistPrimes_reference_tuple_eq_empty]; infer_instance
local instance neZero_top (R : Ranks) : NeZero (R.N R.m) := ⟨by have := N_m_succ R; omega⟩
local instance neZero_rankPred (R : Ranks) : NeZero (R.N R.m - 1) := ⟨by have := rank_X'_eq R; have := rSym_rSD R; unfold rSym at this; omega⟩
end GlobalTheory.Mem.Col2.TypeLev
end


