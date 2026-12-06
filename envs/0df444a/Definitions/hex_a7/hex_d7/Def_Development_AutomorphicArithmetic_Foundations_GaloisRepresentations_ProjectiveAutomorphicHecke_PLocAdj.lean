-- Prove2me | Definitions.hex_a7.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PLocAdj
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PLocAdj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:35:17.794205+00:00
-- url     : https://prove2.me/theorems/a7d71b74-9985-5d01-a97f-71cd37f7d51e
-- title:
--   PLoc Adj
-- statement:
--   Definitions and structural lemmas for PLoc Adj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PLocAdj.lean

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU GlobalTheory.PRep Formalism.L2.Host GlobalTheory.HeckeGal UpperTheory.Gal.CertificateRingHomMap
open scoped Classical
namespace UpperTheory.Gal.CertificateRingHomMap.LocalAdjunction
variable {C V : Type} [Group C] [AddCommGroup V] [Module ℂ V]
structure Lvl (χ : C →* ℂˣ) where
  N : Subgroup C
  nrm : N.Normal
  fin : N.FiniteIndex
  triv : ∀ n ∈ N, χ n = 1
attribute [instance] Lvl.nrm Lvl.fin
noncomputable instance {χ : C →* ℂˣ} (L : Lvl χ) : Fintype (C ⧸ L.N) := Fintype.ofFinite _
noncomputable def Lvl.ofFI {χ : C →* ℂˣ} (N : Subgroup C) (hN : N.FiniteIndex) (h : ∀ n ∈ N, χ n = 1) : Lvl χ :=
  ⟨N.normalCore, inferInstance, inferInstance, fun n hn => h n (Subgroup.normalCore_le N hn)⟩
def Lvl.inf {χ : C →* ℂˣ} (L L' : Lvl χ) : Lvl χ :=
  ⟨L.N ⊓ L'.N, inferInstance, inferInstance, fun n hn => L.triv n hn.1⟩
def Fx (σ : Representation ℂ C V) (N : Subgroup C) (x : V) : Prop := ∀ n ∈ N, σ n x = x
noncomputable def tw (σ : Representation ℂ C V) (χ : C →* ℂˣ) (x : V) (k : C) : V := ((χ k : ℂˣ) : ℂ)⁻¹ • σ k x
noncomputable def av (σ : Representation ℂ C V) (χ : C →* ℂˣ) (L : Lvl χ) : V →ₗ[ℂ] V :=
  (Nat.card (C ⧸ L.N) : ℂ)⁻¹ • ∑ q : C ⧸ L.N, ((χ q.out : ℂˣ) : ℂ)⁻¹ • σ q.out
variable {σ : Representation ℂ C V} {χ : C →* ℂˣ}
def Z (σ : Representation ℂ C V) (χ : C →* ℂˣ) (x : V) : Prop := ∃ L : Lvl χ, Fx σ L.N x ∧ av σ χ L x = 0
end UpperTheory.Gal.CertificateRingHomMap.LocalAdjunction


