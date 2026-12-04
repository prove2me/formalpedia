-- Prove2me | Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
-- name    : Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:33:27.274787+00:00
-- url     : https://prove2.me/theorems/04c44185-535c-59ce-9417-cec19ef57ab2
-- title:
--   Geo Tied P
-- statement:
--   Definitions and structural lemmas for Geo Tied P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedP.lean

import Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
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
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
namespace Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
def InPW (p : ℕ) [Fact p.Prime] (a : DV.KW p) : Prop :=
  ∃ b : WittVector p (AlgebraicClosure (ZMod p)), algebraMap _ (DV.KW p) b = a ∧ b.coeff 0 = 0
def ComplexEmbeddingsCompatible (jc : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (la : PlL D p) (τ : DV.Emb D p) (e : D.host.E →+* D.what₂.LL),
    (jc p la).comp τ = D.what₂.embLL.comp e →
      ∀ x : 𝓞 D.host.E, (InPW p (τ (x : D.host.E)) ↔ la.1.valuation D.what₂.LL (e (x : D.host.E)) < 1)
def CuspTieX (X : DivX D) : Prop :=
  ∀ (j : ℕ), 1 ≤ j → j ≤ D.R.m → ∀ (c : X.Comp j) (x : (X.MjH j).V),
    X.geo.vanishOn (X.Yv j c) (X.Lw j c (DV.kapW D j)) (X.iMj j c x) (X.Ybd j c)
def FormsTieX (X : DivX D) (F : ShimFam D X.geo X.Lev)
    (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (F.U (datW D F.κg j)).Comp) : Prop :=
  ∀ (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (w : WeightFamilies.Wt D j), w.n = D.R.nV → wtOf w = DV.kapW D j →
    ∀ (c : X.Comp j) (x : (X.MjH j).V),
      ∃ f ∈ Submodule.span D.what₂.LL (Set.range (F.forms.cmp j w (eC j h1 h2 c))), HEq (X.iMj j c x) f
def IsoSp (S S' : letI := D.host.cmStar; HSpace D.host.E) : Prop :=
  letI := D.host.cmStar
  ∃ ι : S.V ≃ₗ[D.host.E] S'.V, HSpace.IsIsomEmb S S' ι.toLinearMap ∧
    S.L0.map (ι.toLinearMap.restrictScalars (𝓞 D.host.E)) = S'.L0
def IsoInv (F : ShimFam D G Lev) : Prop :=
  ∀ (w w' : Dat D Lev), IsoSp w.S w'.S → w.κ = w'.κ → w.j = w'.j → ∀ (h : w.Indef) (h' : w'.Indef),
    toShimX (F.U w) h (F.levPr w.κ) (F.levPr_prime w.κ) = toShimX (F.U w') h' (F.levPr w'.κ) (F.levPr_prime w'.κ)
def LevInTie (F : ShimFam D G Lev) (inK : Lev → ℕ → Prop) : Prop :=
  ∀ (w : Dat D Lev) (M : ℕ), (F.U w).pad.levIn M ↔ inK w.κ M
def LevPinW (F : ShimFam D G Lev) : Prop :=
  Nonempty ((F.U (datW D F.κg D.R.m)).Comp ≃ Def.XDef D)
def GeoTiedP (X : DivX D) (inK : X.Lev → ℕ → Prop) : Prop :=
  ∃ (F : ShimFam D X.geo X.Lev) (ePl : ∀ (p : ℕ) [Fact p.Prime], X.PlP p ≃ PlL D p)
    (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (F.U (datW D F.κg j)).Comp),
    TiedX (jC := F.jC) (ng := F.ng) X F.levPr F.levPr_prime F.κg ePl F.U eC ∧ ComplexEmbeddingsCompatible F.jC ∧ CuspTieX X ∧
      IsoInv F ∧ LevInTie F inK
def GeoTiedPL (X : DivX D) (inK : X.Lev → ℕ → Prop) : Prop :=
  ∃ (F : ShimFam D X.geo X.Lev) (ePl : ∀ (p : ℕ) [Fact p.Prime], X.PlP p ≃ PlL D p)
    (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (F.U (datW D F.κg j)).Comp),
    TiedX (jC := F.jC) (ng := F.ng) X F.levPr F.levPr_prime F.κg ePl F.U eC ∧ ComplexEmbeddingsCompatible F.jC ∧ CuspTieX X ∧
      IsoInv F ∧ LevInTie F inK ∧ LevPinW F
variable (D)
def famFlJ (jc : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)) (KO : Type) [Field KO] [NumberField KO]
    (eO : 𝓞 KO ≃+* D.what₂.O) (kL : KO →+* D.what₂.LL) (kL_eO : ∀ x : 𝓞 KO, kL (x : KO) = D.what₂.OtoLL (eO x)) :
    ShimFam D (geoDegenerate D.what₂.LL D.what₂.Tau) PUnit where
  levPr := fun _ => Finset.univ.image D.host.g
  levPr_prime := fun _ p hp => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact D.host.g_prime i
  κg := PUnit.unit
  levPr_κg := rfl
  jC := jc
  ng := ng1
  U := fun w => shimUFl D jc w
  forms := formsFl D KO eO kL kL_eO _ _ _ (fun _ _ => true)
end Formalism.L2.Geo


