-- Prove2me | Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
-- name    : Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T00:55:42.045473+00:00
-- url     : https://prove2.me/theorems/42e10ddb-d766-56e1-ad04-446041dab0e3
-- title:
--   Decorated Frame Diagonal Twist Decoration
-- statement:
--   Definitions and structural lemmas for Decorated Frame Diagonal Twist Decoration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoratedFrameDiagonalTwistDecoration.lean

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
section Fr
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
def DecoSet.SameOn (B : Finset (HeightOneSpectrum (𝓞 E))) (d d' : DecoSet E n ST SG) : Prop := ∀ P ∈ B, d'.1.at P = d.1.at P
def DecoF.repl (p : DecoF E n ST SG Q) (d' : DecoSet E n ST SG) (h : DecoSet.SameOn Q p.deco d') : DecoF E n ST SG Q :=
  ⟨(d', p.1.2), fun P x => by rw [h P.1 P.2]; exact p.2 P x⟩
open Classical in

def DecoF.mv (p : DecoF E n ST SG Q) (d' : DecoSet E n ST SG) : DecoF E n ST SG Q :=
  if h : DecoSet.SameOn Q p.deco d' then p.repl d' h else p
def DecoF.dia1 (P : ST) (a : (𝓞 E ⧸ P.1.asIdeal)ˣ) (p : DecoF E n ST SG Q) : DecoF E n ST SG Q := ⟨(p.1.1.dia1 P a, p.1.2), p.2⟩
def DecoF.upL (p : DecoF E n ST SG Q) (P : ST) (q : 𝓞 E) (x : p.deco.lv P) : DecoF E n ST SG Q := p.mv (p.deco.upL P q x)
def DecoF.dnL (p : DecoF E n ST SG Q) (P : ST) (g : Module.Dual (𝓞 E ⧸ P.1.asIdeal) (p.deco.lk P)) : DecoF E n ST SG Q := p.mv (p.deco.dnL P g)
end Fr
section Yb
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end Yb
end Formalism.L2.Col


