-- Prove2me | Definitions.hex_4b.hex_6f.Def_Formalism_LocalToGlobal_IndefiniteReal_ArithLemmas
-- name    : Formalism_LocalToGlobal_IndefiniteReal_ArithLemmas
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T18:34:25.8798+00:00
-- url     : https://prove2.me/theorems/4b6fccfc-3b21-5d3f-b553-d5b2fa76f106
-- title:
--   Arith Lemmas
-- statement:
--   Definitions and structural lemmas for Arith Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ArithLemmas.lean

import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_9e.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_FormsK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo
namespace Formalism.IndefR.Arith
section Comparison₂
variable {D : D7} {G : DV.Geo D.what₂.LL} {NW : ℕ → ℕ} {CompW : ℕ → Type} [∀ j, Fintype (CompW j)]
  {algW : ∀ j, AlgPkg G D.what₂.Tau (NW j) (CompW j)} {PtY : ℕ → ℕ → Type}
variable (P : FormsPkg D G NW CompW algW PtY) [Algebra P.KO D.what₂.LL]
variable {WL : Type} [AddCommGroup WL] [Module D.what₂.LL WL] [Module P.KO WL] [IsScalarTower P.KO D.what₂.LL WL]
  [Module (𝓞 P.KO) WL] [IsScalarTower (𝓞 P.KO) P.KO WL]
variable {W : (D.what₂.LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G0 : Type} [Group G0]
def TiedTo (j : ℕ) (w : WeightFamilies.Wt D j) (A : FormsL D.what₂.LL P.KO WL W G0) (ι : P.Cusp j w →ₗ[P.KO] WL) : Prop :=
  w.n = D.R.nV ∧ wtOf w = DV.kapW D j ∧ (∀ a : P.KO, algebraMap P.KO D.what₂.LL a = P.kL a) ∧
    Function.Injective ι ∧ (∀ x, x ∈ A.WK ↔ x ∈ LinearMap.range ι) ∧ ∀ F, ι F ∈ A.MK ↔ F ∈ P.Mlat j w
def NormTie (pos : (D.what₂.LL →+* ℂ) → Prop) (c : ℝ) {j : ℕ} {w : WeightFamilies.Wt D j} (A : FormsL D.what₂.LL P.KO WL W G0)
    (ι : P.Cusp j w →ₗ[P.KO] WL) : Prop :=
  ∀ σ, pos σ → ∀ F, A.nrmAt σ (ι F) = c * P.l2NormAlt j w (σ.comp P.kL) F
end Comparison₂
section Fam
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type} {Fam : ShimFam D G Lev} (K : FormsKPkg Fam)
variable [Algebra K.fs.KO D.what₂.LL]
variable {WL : Type} [AddCommGroup WL] [Module D.what₂.LL WL] [Module K.fs.KO WL]
  [IsScalarTower K.fs.KO D.what₂.LL WL] [Module (𝓞 K.fs.KO) WL] [IsScalarTower (𝓞 K.fs.KO) K.fs.KO WL]
variable {W : (D.what₂.LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G0 : Type} [Group G0]
def ActTie (e : G0 ≃* K.Hb) (j : ℕ) (w : WeightFamilies.Wt D j) (A : FormsL D.what₂.LL K.fs.KO WL W G0)
    (ι : K.fs.Cusp j w →ₗ[K.fs.KO] WL) : Prop :=
  ∀ g (F F' : K.fs.Cusp j w), e g • K.fs.inc j w F = K.fs.inc j w F' → A.ρ g (ι F) = ι F'
def CompatibleAtCompactLevel (e : G0 ≃* K.Hb) (pos : (D.what₂.LL →+* ℂ) → Prop) (volRec : ℝ) (j : ℕ) (w : WeightFamilies.Wt D j)
    (A : FormsL D.what₂.LL K.fs.KO WL W G0) (ι : K.fs.Cusp j w →ₗ[K.fs.KO] WL) : Prop :=
  K.κs = Fam.κg ∧ 1 ≤ j ∧ j ≤ D.R.m ∧ TiedTo K.fs j w A ι ∧ ActTie K e j w A ι ∧
    NormTie K.fs pos (Real.sqrt (volRec * dimKap D j)) A ι
end Fam
end Formalism.IndefR.Arith


