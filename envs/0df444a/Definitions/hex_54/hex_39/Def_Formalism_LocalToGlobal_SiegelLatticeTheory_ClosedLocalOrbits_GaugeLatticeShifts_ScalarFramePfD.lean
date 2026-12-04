-- Prove2me | Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:50:15.671566+00:00
-- url     : https://prove2.me/theorems/543967c2-3175-571c-a914-3e640d26ad7b
-- title:
--   Scalar Frame Pf D
-- statement:
--   Definitions and structural lemmas for Scalar Frame Pf D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfD.lean

import Mathlib
import Definitions.hex_d6.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Assembly
variable {D : D7} (Z : LocDat D) (p : PlF D)
def lt (Λ : Submodule (𝓞 D.host.E) (VS D).V) (f g : Fin (D.R.rS + 1) → (VS D).V) (Tn T'n : ℕ) :
    Loc.Term (Vp D p) (Z.M p) D.R.rS where
  abelian₂ := lattice₂ D Z.M p Λ
  f a := sF Z p a • baseChange₂ D p (f a)
  f' b := sF' Z p b • baseChange₂ D p (g b)
  T := (Tn : (D.s.atP p).Fp)
  T' := (T'n : (D.s.atP p).Fp)
structure GFacts (Λ : Submodule (𝓞 D.host.E) (VS D).V) (f g1 g2 : Fin (D.R.rS + 1) → (VS D).V)
    (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) : Prop where
  iso : ∀ x y, (VS D).hT (β x) (β y) = (VS D).hT x y
  lam : ∀ v ∈ Λ, β v ∈ Λ
  lam' : ∀ v ∈ Λ, β.symm v ∈ Λ
  xmap : ∀ a : Fin D.R.rS, β (g1 a.castSucc) ∈
    Submodule.span D.host.E (Set.range fun b : Fin D.R.rS => g2 b.castSucc)
  xmap' : ∀ a : Fin D.R.rS, β.symm (g2 a.castSucc) ∈
    Submodule.span D.host.E (Set.range fun b : Fin D.R.rS => g1 b.castSucc)
  zmap : β (g1 (Fin.last _)) - g2 (Fin.last _) ∈
    Submodule.span D.host.E (Set.range fun b : Fin D.R.rS => g2 b.castSucc)
  fiso : ∀ a b : Fin D.R.rS, (VS D).hT (f a.castSucc) (f b.castSucc) = 0
  g2iso : ∀ a b : Fin D.R.rS, (VS D).hT (g2 a.castSucc) (g2 b.castSucc) = 0
  proj : ∀ y, ∃ u ∈ Submodule.span D.host.E (Set.range (Sum.elim f g1)),
    ∀ i, (VS D).hT (Sum.elim f g1 i) (y - u) = 0
  gram : (Matrix.of fun i k => brS (VS D) (Sum.elim f g1 i) (Sum.elim f g1 k)).det ≠ 0
  theta : ∀ x1, (∀ i, (VS D).hT (Sum.elim f g1 i) x1 = 0) → ∃ x2, (∀ i, (VS D).hT (Sum.elim f g2 i) x2 = 0) ∧
    x1 - x2 ∈ Submodule.span D.host.E (Set.range fun a : Fin D.R.rS => f a.castSucc) ∧
    β x1 - x2 ∈ Submodule.span D.host.E (Set.range fun b : Fin D.R.rS => g2 b.castSucc)
  ratio : GDl f g1 D.R.rS * GDl f g2 (D.R.rS + 1) = GDl f g2 D.R.rS * GDl f g1 (D.R.rS + 1)
  omp : GDl f g2 (D.R.rS + 1) • Gom' f g1 - GDl f g1 (D.R.rS + 1) • Gom' f g2 ∈
    Submodule.span D.host.E (Set.range fun a : Fin D.R.rS => f a.castSucc)
  om : star (GDl f g2 (D.R.rS + 1)) • β (Gom f g1) - star (GDl f g1 (D.R.rS + 1)) • Gom f g2 ∈
    Submodule.span D.host.E (Set.range fun b : Fin D.R.rS => g2 b.castSucc)
end Assembly
end Formalism.L2.SG.Pf.ScalarFramePf


