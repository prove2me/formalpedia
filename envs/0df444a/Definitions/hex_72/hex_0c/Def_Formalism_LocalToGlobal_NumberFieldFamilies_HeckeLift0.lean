-- Prove2me | Definitions.hex_72.hex_0c.Def_Formalism_LocalToGlobal_NumberFieldFamilies_HeckeLift0
-- name    : Formalism_LocalToGlobal_NumberFieldFamilies_HeckeLift0
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:17:30.485807+00:00
-- url     : https://prove2.me/theorems/720c1282-fe47-5f6c-bf1e-540dc7fe4de0
-- title:
--   Hecke Lift0
-- statement:
--   Definitions and structural lemmas for Hecke Lift0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/HeckeLift0.lean

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCBase
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_9f.hex_d1.Thm_Formalism_L2_Fam_NPC_BaseC_ecC_w
import Theorems.hex_27.hex_fd.Thm_Formalism_L2_Fam_NPC_BaseC_iVC_basis
import Theorems.hex_0b.hex_d5.Thm_Formalism_L2_Fam_NPC_BaseC_oc_adic
import Theorems.hex_98.hex_6d.Thm_Formalism_L2_Fam_NPC_BaseC_oc_complete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N Formalism.L2
namespace Formalism.L2.Fam.NPC.BaseC
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R)
structure MtReal0 (μ : what₂.Tup) (j : ℕ) where
  wt : NG.AlgWt H.E R.nV
  J : Subgroup (GAf H.E R.nV)
  χ : J →* ℂˣ
  J_open : ∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong H.E R.nV N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1
  real : what₂.Mt μ j →ₗ[ℂ] (GAf H.E R.nV → wt.W)
  real_inj : Function.Injective real
  real_range : LinearMap.range real = NG.TypeSp wt.ρ J χ
abbrev MtFam0 : Type 1 := ∀ (μ : what₂.Tup) (j : ℕ), 1 ≤ j → j ≤ R.m → MtReal0 H what₂ μ j
variable {H what₂}
def HeckeLift0 (M : MtFam0 H what₂) (Qw : what₂.places.Pl → Finset (HeightOneSpectrum (𝓞 H.E))) : Prop :=
  ∀ (j : ℕ) (w : what₂.places.Pl) (v : HeightOneSpectrum (𝓞 H.E)) (k : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ R.m),
    GenAt0 H (what₂.places.resChar w) (Qw w) v k →
    ∃ T : Module.End what₂.LL (what₂.MtL (what₂.muTw w) j), ∀ (s : SplitPlace H.E)
      (ϖ : HeightOneSpectrum.adicCompletion (↥(maximalRealSubfield H.E)) s.v),
      IsConjPl H v s.w → IsUnif H.E s.v ϖ → ∀ x,
        (M (what₂.muTw w) j h1 h2).real (what₂.jMt (what₂.muTw w) j (T x)) = NG.tN (M (what₂.muTw w) j h1 h2).J s ϖ k ((M (what₂.muTw w) j h1 h2).real (what₂.jMt (what₂.muTw w) j x))
variable (M : MtFam0 H what₂) (Qw : what₂.places.Pl → Finset (HeightOneSpectrum (𝓞 H.E))) (hR : HeckeLift0 M Qw)
open Classical in

def hLC (j : ℕ) (w : what₂.places.Pl) (v : HeightOneSpectrum (𝓞 H.E)) (k : ℕ) :
    Module.End what₂.LL (what₂.MtL (what₂.muTw w) j) :=
  if h : (1 ≤ j ∧ j ≤ R.m) ∧ GenAt0 H (what₂.places.resChar w) (Qw w) v k then (hR j w v k h.1.1 h.1.2 h.2).choose else 0
variable (X : CoefIn what₂)
def hKC (j : ℕ) (w : what₂.places.Pl) (v : HeightOneSpectrum (𝓞 H.E)) (k : ℕ) :
    Module.End (FractionRing (OcC X j w)) (VC X j w) :=
  (hLC M Qw hR j w v k).baseChange (FractionRing (OcC X j w))
theorem hKC_def (j : ℕ) (w : what₂.places.Pl) (v : HeightOneSpectrum (𝓞 H.E)) (k : ℕ) (x : what₂.MtL (what₂.muTw w) j) :
    hKC M Qw hR X j w v k (iVC X j w x) = iVC X j w (hLC M Qw hR j w v k x) :=
  LinearMap.baseChange_tmul _ _ _
def SplitK : Prop :=
  ∀ j w v k, GenAt0 H (what₂.places.resChar w) (Qw w) v k → ⨆ μ, (hKC M Qw hR X j w v k).maxGenEigenspace μ = ⊤
def baseC (hS : SplitK M Qw hR X) : LocBase0 H what₂ where
  Oc := OcC X
  Oc_adic := oc_adic X
  Oc_complete := oc_complete X
  ec := ecC X
  ec_w := ecC_w X
  V := VC X
  iV := iVC X
  iV_basis := iVC_basis X
  Qw := Qw
  hL := hLC M Qw hR
  hK := hKC M Qw hR X
  hK_def := hKC_def M Qw hR X
  split := hS
end Formalism.L2.Fam.NPC.BaseC


