-- Prove2me | Definitions.hex_b5.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_DataExOf
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_DataExOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:26:45.485839+00:00
-- url     : https://prove2.me/theorems/b5063398-b38d-555c-ab19-700b6556e4e4
-- title:
--   Data Ex Of
-- statement:
--   Definitions and structural lemmas for Data Ex Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/DataExOf.lean

import Definitions.hex_c9.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupExOf
import Definitions.hex_21.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GlobalTheory
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
set_option synthInstance.maxHeartbeats 200000
namespace PositivityTheory.Rg.BcB.F
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
structure GenIn (π : Submodule ℂ (UA E n → ℂ)) (S T : Finset (HeightOneSpectrum (𝓞 E)))
    (K : ∀ w : HeightOneSpectrum (𝓞 E), Subgroup (GL (Fin n) (w.adicCompletion E)))
    (W : ∀ N : ℕ, Submodule ℂ (Kinf E N → ℂ)) where
  ι : Type
  [ft : Fintype ι]
  [ne : Nonempty ι]
  B : ι → Block E
  I : Type
  [fI : Fintype I]
  d : ℕ
  blk : Fin d → I
  Γ : Type
  g : Γ → ∀ s, BGen (B s)
  c : Γ → I → ℂ
  β : ∀ s, PT (B s)
  m : ℕ
  u : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)
  v : EuclideanSpace ℂ (Fin d)
  i₀ : I
  a₀ : Γ
  ok : ∀ x s, (g x s).Ok
  βok : ∀ s, (β s).Ok
  comm : ∀ x y s, Commute (g x s).op (g y s).op
  commStar : ∀ x y s, Commute (g x s).op (star (g y s).op)
  βcomm : ∀ s x, Commute (β s).op (g x s).op ∧ Commute (β s).op (star (g x s).op)
  ucomm : ∀ x, Commute u (Eig.diagOp blk (c x)) ∧ Commute u (star (Eig.diagOp blk (c x)))
  v_ne : v ≠ 0
  uv : u v = v
  vblk : ∀ x, Eig.diagOp blk (c x) v = c x i₀ • v ∧ star (Eig.diagOp blk (c x)) v = starRingEnd ℂ (c x i₀) • v
  a₀ne : c a₀ i₀ ≠ 0
section Generic
variable {ι : Type} [Fintype ι] [Nonempty ι] {H : ι → Type} [∀ s, NormedAddCommGroup (H s)]
  [∀ s, InnerProductSpace ℂ (H s)] [∀ s, CompleteSpace (H s)] {d : ℕ} {Γ : Type}
def GBound (gen : Γ → Prod' H d) (a₀ : Γ) (β : ∀ s, H s →L[ℂ] H s) (m : ℕ)
    (u : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) : Prop :=
  ∀ a ∈ StarAlgebra.adjoin ℂ (Set.range gen), (∃ b ∈ StarAlgebra.adjoin ℂ (Set.range gen), a = b * gen a₀) →
    ∃ (C : ℝ) (N j : ℕ), ∀ᶠ k : ℕ in Filter.atTop,
      ‖LinearMap.trace ℂ _ (((u * a.2) ^ k : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
        EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))‖ ≤
        C * (1 + k) ^ N * Finset.univ.sup' Finset.univ_nonempty (fun s => ‖(β s ^ m * a.1 s) ^ (k - j)‖)
def GRead (gen : Γ → Prod' H d) (β : ∀ s, H s →L[ℂ] H s) (m : ℕ) (v : EuclideanSpace ℂ (Fin d)) (Q : Prop) : Prop :=
  ∀ (s : ι) (χ : StarAlgebra.adjoin ℂ
      (Set.range (fun a : StarAlgebra.adjoin ℂ (Set.range gen) => (a : Prod' H d).1 s) ∪ {star (β s ^ m) * β s ^ m})
        →⋆ₐ[ℂ] ℂ),
    (∀ x, ‖χ x‖ ≤ ‖(x : H s →L[ℂ] H s)‖) →
    (∀ a : StarAlgebra.adjoin ℂ (Set.range gen), a.1.2 v ≠ 0 → ∃ c : ℂ, a.1.2 v = c • v ∧
      χ ⟨a.1.1 s, StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨a, rfl⟩)⟩ = c) →
    χ ⟨star (β s ^ m) * β s ^ m, StarAlgebra.subset_adjoin ℂ _ (Or.inr rfl)⟩ ≠ 0 → Q
end Generic
namespace GenIn
variable {π : Submodule ℂ (UA E n → ℂ)} {S T : Finset (HeightOneSpectrum (𝓞 E))}
  {K : ∀ w : HeightOneSpectrum (𝓞 E), Subgroup (GL (Fin n) (w.adicCompletion E))} {W : ∀ N : ℕ, Submodule ℂ (Kinf E N → ℂ)}
  (G : GenIn π S T K W)
attribute [instance] GenIn.ft GenIn.ne GenIn.fI
abbrev H (s : G.ι) : Type := (G.B s).Hb
instance instNH (s : G.ι) : NormedAddCommGroup (G.H s) := inferInstanceAs (NormedAddCommGroup (G.B s).Hb)
instance instIH (s : G.ι) : InnerProductSpace ℂ (G.H s) := inferInstanceAs (InnerProductSpace ℂ (G.B s).Hb)
instance instCH (s : G.ι) : CompleteSpace (G.H s) := inferInstanceAs (CompleteSpace (G.B s).Hb)
def gen (x : G.Γ) : Prod' G.H G.d := (fun s => (G.g x s).op, Eig.diagOp G.blk (G.c x))
def βop (s : G.ι) : G.H s →L[ℂ] G.H s := (G.β s).op
def Bound : Prop := GBound (H := G.H) G.gen G.a₀ G.βop G.m G.u
def Read : Prop := GRead (H := G.H) G.gen G.βop G.m G.v (∃ D : Pre E n, TOut π S T K W D)
def DiagComm : Prop := ∀ (I : Type) (d : ℕ) (blk : Fin d → I) (c c' : I → ℂ),
  Commute (Eig.diagOp blk c) (Eig.diagOp blk c') ∧ Commute (Eig.diagOp blk c) (star (Eig.diagOp blk c'))
end GenIn
def GenToData : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : Submodule ℂ (UA E n → ℂ))
  (S T : Finset (HeightOneSpectrum (𝓞 E))) (K : ∀ w : HeightOneSpectrum (𝓞 E), Subgroup (GL (Fin n) (w.adicCompletion E)))
  (W : ∀ N : ℕ, Submodule ℂ (Kinf E N → ℂ)) (G : GenIn π S T K W), GenIn.DiagComm → G.Bound → G.Read →
  Nonempty (RunData π S T K W)
def GenEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, 1 ≤ n →
  ∀ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π → ∀ S : Finset (HeightOneSpectrum (𝓞 E)), S.card ≤ 1 →
    ∃ (K : ∀ w : HeightOneSpectrum (𝓞 E), Subgroup (GL (Fin n) (w.adicCompletion E)))
      (W : ∀ N : ℕ, Submodule ℂ (Kinf E N → ℂ)), IsLevel K ∧ (∀ N, FiniteDimensional ℂ (W N)) ∧
      ∀ T : Finset (HeightOneSpectrum (𝓞 E)), ∃ G : GenIn π S T K W, G.Bound ∧ G.Read
end PositivityTheory.Rg.BcB.F
end


