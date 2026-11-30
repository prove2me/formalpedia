-- Prove2me | Definitions.hex_a1.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RefilledStagesRecord
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RefilledStagesRecord
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:00:24.860271+00:00
-- url     : https://prove2.me/theorems/a1fb11df-2f04-5445-a947-1cd12a288eed
-- title:
--   Refilled Stages Record
-- statement:
--   Definitions and structural lemmas for Refilled Stages Record, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/RefilledStagesRecord.lean

import Mathlib
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.SRe
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
structure SNew (D : D7) : Type 1 where
  s : Formalism.MainNotions.S.Draft.SData D.R D.host.F D.host.E D.conjF D.what₂.Word D.what₂.Tau D.hcW
  s_HH : Module.finrank ℂ s.HH = D.what₂.Dall
  s_Cu : ∀ u, s.Cu u ≃ₗ[ℂ] (D.mem u).A.Mu0
  s_PlF : s.PlF ≃ HeightOneSpectrum (𝓞 D.host.F)
  s_Cu_isom : ∀ u (x y : s.Cu u), inner ℂ x y =
    (D.fm u).ipC 0 ((s_Cu u x : (D.mem u).A.Mu0) : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ)
      ((s_Cu u y : (D.mem u).A.Mu0) : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ)
  sEE : D.what₂.EE →ₗᵢ⋆[ℂ] s.HH
def mix {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
    {Word Tau : Type} {hc : Word → Tau → HCParam R} (s t : Formalism.MainNotions.S.Draft.SData R F E sig Word Tau hc) :
    Formalism.MainNotions.S.Draft.SData R F E sig Word Tau hc :=
  { t with
    cdScale := s.cdScale, cdScale_pos := s.cdScale_pos, Del := s.Del, Del_pos := s.Del_pos, cloud_gap := s.cloud_gap
    letter := s.letter, letter_inj := s.letter_inj, u_letter := s.u_letter, atP := s.atP }
def reS (D : D7) (Z : SNew D) : D7 :=
  { D with
    s := mix D.s Z.s
    s_split := D.s_split
    s_HH := Z.s_HH
    s_Cu := Z.s_Cu
    s_PlF := Z.s_PlF
    s_Cu_isom := Z.s_Cu_isom
    sEE := Z.sEE }
def SNew.self (D : D7) : SNew D := ⟨D.s, D.s_HH, D.s_Cu, D.s_PlF, D.s_Cu_isom, D.sEE⟩
def reStage (X : Stages) (Z : SNew X.toD7) : SStage X.B X.C X.W where
  dsig := X.S.dsig
  dsig_pos := X.S.dsig_pos
  s := mix X.S.s Z.s
  s_split := X.S.s_split
  s_HH := Z.s_HH
  s_Cu := Z.s_Cu
  s_PlF := Z.s_PlF
  s_Cu_isom := Z.s_Cu_isom
  sEE := Z.sEE
def reStages (X : Stages) (Z : SNew X.toD7) : Stages := { X with S := reStage X Z }
section
variable (D : D7) (Z : SNew D)
end
end GlobalTheory.Mem.SRe
end


