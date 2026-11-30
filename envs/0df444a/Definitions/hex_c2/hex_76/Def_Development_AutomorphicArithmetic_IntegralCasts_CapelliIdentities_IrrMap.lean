-- Prove2me | Definitions.hex_c2.hex_76.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrrMap
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrrMap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:40:44.737637+00:00
-- url     : https://prove2.me/theorems/c2761b34-d772-411d-8e12-b832ddf217e7
-- title:
--   Irr Map
-- statement:
--   Definitions and structural lemmas for Irr Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrrMap.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.Qi38.Irr :
    {R : Type} →
      [inst : CommRing R] →
        {H : Type} →
          [inst_1 : Group H] →
            {n : Type} →
              [inst_2 : Fintype n] →
                [inst_3 : DecidableEq n] →
                  @MonoidHom H (Matrix n n R)
                      (@MulOneClass.toMulOne H
                        (@Monoid.toMulOneClass H (@DivInvMonoid.toMonoid H (@Group.toDivInvMonoid H inst_1))))
                      (@Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid n R inst_2 inst_3
                        (@MulOneClass.toMulOne R
                          (@MulZeroOneClass.toMulOneClass R
                            (@instMulZeroOneClassOfSemiring R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                        (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))) →
                    Prop :=
    fun {R : Type} [inst : CommRing R] {H : Type} [inst_1 : Group H] {n : Type} [inst_2 : Fintype n]
        [inst_3 : DecidableEq n]
        (r :
          @MonoidHom H (Matrix n n R)
            (@MulOneClass.toMulOne H (@Monoid.toMulOneClass H (@DivInvMonoid.toMonoid H (@Group.toDivInvMonoid H inst_1))))
            (@Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid n R inst_2 inst_3
              (@MulOneClass.toMulOne R
                (@MulZeroOneClass.toMulOneClass R
                  (@instMulZeroOneClassOfSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
              (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))) ↦
      @Eq
        (@Submodule R (Matrix n n R) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@Matrix.addCommMonoid n n R
            (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
          (@Matrix.module n n R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
            (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
        (@Submodule.span R (Matrix n n R) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@Matrix.addCommMonoid n n R
            (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
          (@Matrix.module n n R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
            (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
          (@Set.range (Matrix n n R) H
            (@DFunLike.coe
              (@MonoidHom H (Matrix n n R)
                (@MulOneClass.toMulOne H
                  (@Monoid.toMulOneClass H (@DivInvMonoid.toMonoid H (@Group.toDivInvMonoid H inst_1))))
                (@Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid n R inst_2 inst_3
                  (@MulOneClass.toMulOne R
                    (@MulZeroOneClass.toMulOneClass R
                      (@instMulZeroOneClassOfSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                  (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
              H (fun (x : H) ↦ Matrix n n R)
              (@MonoidHom.instFunLike H (Matrix n n R)
                (@MulOneClass.toMulOne H
                  (@Monoid.toMulOneClass H (@DivInvMonoid.toMonoid H (@Group.toDivInvMonoid H inst_1))))
                (@Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid n R inst_2 inst_3
                  (@MulOneClass.toMulOne R
                    (@MulZeroOneClass.toMulOneClass R
                      (@instMulZeroOneClassOfSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                  (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
              r)))
        (@Top.top
          (@Submodule R (Matrix n n R) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@Matrix.addCommMonoid n n R
              (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
            (@Matrix.module n n R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
              (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
              (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
          (@Submodule.instTop R (Matrix n n R) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@Matrix.addCommMonoid n n R
              (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
            (@Matrix.module n n R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
              (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
              (@Semiring.toModule R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))))
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qi38.modFun :
    {O M ι : Type} →
      [inst : CommRing O] →
        [inst_1 : AddCommGroup M] →
          [@_root_.Module O M (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst))
                (@AddCommGroup.toAddCommMonoid M inst_1)] →
            @_root_.Module O (ι → M) (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst))
              (@Pi.addCommMonoid ι (fun (a : ι) ↦ M) fun (i : ι) ↦ @AddCommGroup.toAddCommMonoid M inst_1) :=
    fun {O M ι : Type} [inst : CommRing O] [inst_1 : AddCommGroup M]
        [inst_2 :
          @_root_.Module O M (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst))
            (@AddCommGroup.toAddCommMonoid M inst_1)] ↦
      @Pi.Function.module ι O M (@CommSemiring.toSemiring O (@CommRing.toCommSemiring O inst))
        (@AddCommGroup.toAddCommMonoid M inst_1) inst_2
attribute [local instance] UpperTheory.Reformulated.B.Qi38.modFun
noncomputable def UpperTheory.Reformulated.B.Qi38.mapRep :
    {R R' : Type} →
      [inst : CommRing R] →
        [inst_1 : CommRing R'] →
          {H : Type} →
            [inst_2 : Group H] →
              {n : Type} →
                [inst_3 : Fintype n] →
                  [inst_4 : DecidableEq n] →
                    @RingHom R R'
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                        (@Semiring.toNonAssocSemiring R'
                          (@CommSemiring.toSemiring R' (@CommRing.toCommSemiring R' inst_1))) →
                      @MonoidHom H (Matrix n n R)
                          (@MulOneClass.toMulOne H
                            (@Monoid.toMulOneClass H (@DivInvMonoid.toMonoid H (@Group.toDivInvMonoid H inst_2))))
                          (@Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid n R inst_3 inst_4
                            (@MulOneClass.toMulOne R
                              (@MulZeroOneClass.toMulOneClass R
                                (@instMulZeroOneClassOfSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                            (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))) →
                        @MonoidHom H (Matrix n n R')
                          (@MulOneClass.toMulOne H
                            (@Monoid.toMulOneClass H (@DivInvMonoid.toMonoid H (@Group.toDivInvMonoid H inst_2))))
                          (@Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid n R' inst_3 inst_4
                            (@MulOneClass.toMulOne R'
                              (@MulZeroOneClass.toMulOneClass R'
                                (@instMulZeroOneClassOfSemiring R'
                                  (@CommSemiring.toSemiring R' (@CommRing.toCommSemiring R' inst_1)))))
                            (@Semiring.toAddCommMonoid R'
                              (@CommSemiring.toSemiring R' (@CommRing.toCommSemiring R' inst_1)))) :=
    fun {R R' : Type} [inst : CommRing R] [inst_1 : CommRing R'] {H : Type} [inst_2 : Group H] {n : Type}
        [inst_3 : Fintype n] [inst_4 : DecidableEq n]
        (f :
          @RingHom R R' (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
            (@Semiring.toNonAssocSemiring R' (@CommSemiring.toSemiring R' (@CommRing.toCommSemiring R' inst_1))))
        (r :
          @MonoidHom H (Matrix n n R)
            (@MulOneClass.toMulOne H (@Monoid.toMulOneClass H (@DivInvMonoid.toMonoid H (@Group.toDivInvMonoid H inst_2))))
            (@Matrix.instMulOneOfFintypeOfDecidableEqOfAddCommMonoid n R inst_3 inst_4
              (@MulOneClass.toMulOne R
                (@MulZeroOneClass.toMulOneClass R
                  (@instMulZeroOneClassOfSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
              (@Semiring.toAddCommMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))) ↦
      @MonoidHom.comp H (Matrix n n R) (Matrix n n R')
        (@MulOneClass.toMulOne H (@Monoid.toMulOneClass H (@DivInvMonoid.toMonoid H (@Group.toDivInvMonoid H inst_2))))
        (@MulOneClass.toMulOne (Matrix n n R)
          (@MulZeroOneClass.toMulOneClass (Matrix n n R)
            (@NonAssocSemiring.toMulZeroOneClass (Matrix n n R)
              (@Matrix.nonAssocSemiring n R
                (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) inst_3
                inst_4))))
        (@MulOneClass.toMulOne (Matrix n n R')
          (@MulZeroOneClass.toMulOneClass (Matrix n n R')
            (@NonAssocSemiring.toMulZeroOneClass (Matrix n n R')
              (@Matrix.nonAssocSemiring n R'
                (@Semiring.toNonAssocSemiring R' (@CommSemiring.toSemiring R' (@CommRing.toCommSemiring R' inst_1))) inst_3
                inst_4))))
        (@RingHom.toMonoidHom (Matrix n n R) (Matrix n n R')
          (@Matrix.nonAssocSemiring n R
            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))) inst_3 inst_4)
          (@Matrix.nonAssocSemiring n R'
            (@Semiring.toNonAssocSemiring R' (@CommSemiring.toSemiring R' (@CommRing.toCommSemiring R' inst_1))) inst_3
            inst_4)
          (@RingHom.mapMatrix n R R' inst_3 inst_4
            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
            (@Semiring.toNonAssocSemiring R' (@CommSemiring.toSemiring R' (@CommRing.toCommSemiring R' inst_1))) f))
        r


