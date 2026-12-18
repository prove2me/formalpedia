-- Prove2me | Definitions.hex_1e.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_InstFintypeInertBlockIndex
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_InstFintypeInertBlockIndex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T23:58:25.058918+00:00
-- url     : https://prove2.me/theorems/1e52c6df-16b3-5c0e-942c-fa26a01217f2
-- title:
--   Inst Fintype Inert Block Index
-- statement:
--   Definitions and structural lemmas for Inst Fintype Inert Block Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/InstFintypeInertBlockIndex.lean

import Definitions.hex_ce.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_CompFixSAlt
import Definitions.hex_80.hex_89.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameBoundSpaces_MemULOfSplit
import Definitions.hex_eb.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocOk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.FX
open PositivityTheory.Rg.BcB.F
section
variable {hR : Rd.ReadLimit} {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {π : Submodule ℂ (UA E n → ℂ)} {S : Finset (Pl E)}
abbrev inertBlockIndex (F₀ : Frame0 hR π S) : Type :=
  Σ i : F₀.C.ι, Σ s : {s : Finset (Fin (n / 2)) // LocData.admitted n (F₀.C.a i) s},
    {ex : Fin (F₀.C.a i) ⊕ Fin (n - F₀.C.a i) ≃ Fin n //
      (∀ j, ex (.inl j) = (symIdx n (F₀.C.a i % 2 = 1) s.1).orderEmbOfFin s.2.2.1 j) ∧
        ∀ j, ex (.inr j) = (symIdx n ((n - F₀.C.a i) % 2 = 1) s.1ᶜ).orderEmbOfFin s.2.2.2 j}
instance instFintypeInertBlockIndex (F₀ : Frame0 hR π S) : Fintype (inertBlockIndex F₀) := by
  haveI := F₀.C.ft
  unfold inertBlockIndex
  infer_instance
end
end PositivityTheory.Rg.BcB.F.FX
end


