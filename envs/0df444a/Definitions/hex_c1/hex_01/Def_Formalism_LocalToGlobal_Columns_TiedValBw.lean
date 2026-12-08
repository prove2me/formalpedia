-- Prove2me | Definitions.hex_c1.hex_01.Def_Formalism_LocalToGlobal_Columns_TiedValBw
-- name    : Formalism_LocalToGlobal_Columns_TiedValBw
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T04:18:09.81714+00:00
-- url     : https://prove2.me/theorems/c101d84c-d5f9-56ea-9f27-b2343f791099
-- title:
--   Tied Val Bw
-- statement:
--   Definitions and structural lemmas for Tied Val Bw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValBw.lean

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_72.hex_53.Def_Formalism_LocalToGlobal_Columns_TiedAtT
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ)
def Val.Bw (Pl : Rows.Places X.K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 X.K)) (Q : ValCrd W Λ σ₀ u i)
    (Pv : {P // P ∈ Pr.vT u} → Ideal (𝓞 X.E)) : Prop :=
  ∀ w, Pl.resChar w = Pr.T u → seenC Pr u (pw w) →
    ∀ (v : {P // P ∈ Pr.vT u}) (x : (stepGSD W Λ u i).EqFun),
      x ∈ Submodule.span (intW Pl w) (stepBv W Λ u i v : Set (stepGSD W Λ u i).EqFun) ↔
    ∀ (c : StCl W Λ u i) (B B' : GL (Fin (R.N i)) X.E),
      IsLocBasis (Pr.T u) (dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c) : Set _) B →
      IsLocBasis (Pr.T u) ((Q.lat c ⊔ Pv v • dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c) :
        Submodule (𝓞 X.E) (Fin (R.N i) → X.E)) : Set _) B' →
      ∃ P ∈ IntSpanG σ₀ Pl w (W.lamN u i), ∀ z, (stepEv W Λ σ₀ hσ u i).emb x c z =
        fnOf _ (shiftOf Q.lt)
          (fun τ => @ite _ (τ = tauOfR hX hPr u (pw w) v) (Classical.propDecidable _)
            (atInf Q.emb (B'⁻¹ : GL (Fin (R.N i)) X.E).1 τ) (atInf Q.emb (B⁻¹ : GL (Fin (R.N i)) X.E).1 τ)) P
          (valEY W Λ σ₀ u i Q z)
end Gen
section Rec
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (u : d.what₂.Word) (i : ℕ)
  (hi : i ≤ d.R.m)
end Rec
end Formalism.L2.Col


