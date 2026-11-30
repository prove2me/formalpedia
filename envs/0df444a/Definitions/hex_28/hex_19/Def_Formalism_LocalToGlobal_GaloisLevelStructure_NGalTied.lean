-- Prove2me | Definitions.hex_28.hex_19.Def_Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
-- name    : Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:52:19.254796+00:00
-- url     : https://prove2.me/theorems/281961d6-2e47-4de9-965b-1cb4fd1e8fbe
-- title:
--   NGal Tied
-- statement:
--   Definitions and structural lemmas for NGal Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/NGalTied.lean

import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_70.hex_1f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAutLoc
import Definitions.hex_ec.hex_f4.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_NormalizedHeckeData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
namespace Formalism.L2
structure AUTied (D : D7) (L : LPTiedPlaceholder D) (M : MtFam D) (A : AVTied D M) where

  cls : ∀ j, 1 ≤ j → j ≤ D.R.m → NG.AutRep D.host.E D.R.nV → D.nbc.AU j
  surj : ∀ j h1 h2, Function.Surjective (cls j h1 h2)
  iso : ∀ j h1 h2 π π', cls j h1 h2 π = cls j h1 h2 π' ↔ π.Iso π'

  mult : ∀ j h1 h2 π, D.nbc.multAU j (cls j h1 h2 π) = π.mult

  sph : ∀ j h1 h2 π (w : PlE D.host) v, ¬ IsSplitPl D.host w → NG.OverPl w v →
    (D.nbc.sphAU j (cls j h1 h2 π) w ↔ π.SphAt v)

  sat : ∀ j h1 h2 π v (w : PlE D.host), NG.OverPl w v → ∀ (Dv : InertDatum D.host.E D.R.nV v w), (∃ α, NG.SatAt π Dv α) →
    ∃ α, NG.SatAt π Dv α ∧ D.nbc.satAU j (cls j h1 h2 π) w = Finset.univ.val.map α

  clsWt : ∀ j, 1 ≤ j → j ≤ D.R.m → NG.AlgWt D.host.E D.R.nV → D.nbc.Wt j
  surjWt : ∀ j h1 h2, Function.Surjective (clsWt j h1 h2)
  isoWt : ∀ j h1 h2 a b, clsWt j h1 h2 a = clsWt j h1 h2 b ↔ a.Iso b

  wt : ∀ j h1 h2 π a, π.toAlgWt.IsDual a → D.nbc.wtAU j (cls j h1 h2 π) = clsWt j h1 h2 a

  infW : ∀ j h1 h2 a (τ : D.host.E →+* ℂ) lam, a.HWAt τ lam → D.nbc.infW j (clsWt j h1 h2 a) τ = NG.infOf lam

  emb : ∀ i P, D.nbc.embAV i P = cls (D.nd.j i) (D.nd.j_range i).1 (D.nd.j_range i).2 (A.rep i P)
structure NGalTied (D : D7) where
  fr : OmFrame D
  lp : LPTiedPlaceholder D
  mt : MtFam D
  hecke : HeckeTied D mt
  av : AVTied D mt
  au : AUTied D lp mt av

  rational : HeckeRational D mt

  tup : D.what₂.Tup → Fin D.R.m → Host.HChar D.host.E

  level : LevelTied D mt tup
end Formalism.L2


